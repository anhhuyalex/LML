/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.L2Projection
import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.SequentialDecoupling
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
import LeanMachineLearning.ForMathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.CondDistrib
-- Exact equality depends on the chosen disintegration, whose definition is not exposed.
import all Mathlib.Probability.Kernel.CondDistrib
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions
import LeanMachineLearning.ForMathlib.Probability.Kernel.Composition.Lemmas

/-!
# Conditional expectations only depend on the joint law

Everything that is computed from a conditional expectation `P[Z | σ(B)]` is determined by the law of
the pair `(B, Z)`:

* if `(B, Z)` and `(B, Z')` have the same law, then `P[Z | σ(B)] = P[Z' | σ(B)]` almost surely
  (`condExp_ae_eq_of_identDistrib`);
* if `(B, Z)` and `(B', Z')` have the same law, then the `L²` norms of `P[Z | σ(B)]` and
  `P'[Z' | σ(B')]` agree, even on different probability spaces
  (`integral_sq_condExp_eq_of_identDistrib`);
* if `(B, Z)` and `(B', Z)` have the same law and `σ(B) ⊆ σ(B')`, then
  `P[Z | σ(B)] = P[Z | σ(B')]` almost surely
  (`condExp_ae_eq_of_comap_le_of_identDistrib`).

The random element `B` takes values in an arbitrary measurable space. The third statement is how
exchangeability enters the proofs of Lemmas 1.5 and 1.6 of [Panchenko, 2013, §1.4]: if the law of a
family is invariant under a re-indexing which fixes the target, then the target is predicted as well
from the re-indexed family as from the whole family (`condExp_comp_ae_eq_compl_of_identDistrib`).
Together with sequential conditioning this gives conditional independence of the variables of the
family (`condExp_finset_prod_comp_eq_prod_condExp_of_identDistrib`).

If `A` takes values in a standard Borel space, the conditional expectation `P[F ∘ A | σ(B)]` is the
function `y ↦ ∫ F d(condDistrib A B P y)` of `B`, and `condDistrib A B P` is by definition the
disintegration of the joint law `P.map (B, A)`.

## Main declarations

* `ProbabilityTheory.condExp_ae_eq_of_identDistrib` (Banach-valued)
* `ProbabilityTheory.integral_sq_condExp_comp_eq_integral_condDistrib`
* `ProbabilityTheory.integral_sq_condExp_eq_of_identDistrib`
* `ProbabilityTheory.condExp_ae_eq_of_comap_le_of_identDistrib`
* `ProbabilityTheory.condExp_ae_eq_of_range_subset`,
  `ProbabilityTheory.condExp_comp_ae_eq_compl_of_identDistrib`: the common core of Lemmas 1.5 and
  1.6.
* `ProbabilityTheory.condExp_finset_prod_comp_eq_prod_condExp_of_identDistrib`: the common core of
  Eqs. (1.88) and (1.94).
* `ProbabilityTheory.condExp_ae_eq_integral_condDistrib_of_identDistrib`: the conditional
  expectation as an integral against the conditional law of another pair with the same joint law.
* `ProbabilityTheory.condDistrib_swap_ae_eq`: the conditional law given an exchangeable pair is
  symmetric in the pair.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace ProbabilityTheory

variable {Ω Ω' β E : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {mβ : MeasurableSpace β} {mE : MeasurableSpace E} {P : Measure Ω} {P' : Measure Ω'} {B : Ω → β}

/-- **The conditional expectation is determined by the joint law.** If `(B, Z)` and `(B, Z')` have
the same law, where `Z` is integrable with values in a Banach space, then `P[Z | σ(B)]` and
`P[Z' | σ(B)]` coincide almost surely: both have the same integral over every set `{B ∈ A}`. -/
theorem condExp_ae_eq_of_identDistrib [IsFiniteMeasure P] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] [MeasurableSpace G] [BorelSpace G] {Z Z' : Ω → G}
    (hB : Measurable B) (hZ : Integrable Z P)
    (h : IdentDistrib (fun ω => (B ω, Z ω)) (fun ω => (B ω, Z' ω)) P P) :
    P[Z | mβ.comap B] =ᵐ[P] P[Z' | mβ.comap B] := by
  have hZ' : Integrable Z' P := (h.comp measurable_snd).integrable_snd hZ
  refine ae_eq_condExp_of_forall_setIntegral_eq hB.comap_le hZ'
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  rintro _ ⟨A, hA, rfl⟩ -
  rw [setIntegral_condExp hB.comap_le hZ ⟨A, hA, rfl⟩, ← integral_indicator (hB hA),
    ← integral_indicator (hB hA)]
  exact (h.comp (u := (Prod.fst ⁻¹' A).indicator Prod.snd)
    (measurable_snd.indicator (measurable_fst hA))).integral_eq

section Standard

variable [StandardBorelSpace E] [Nonempty E] {A : Ω → E}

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

/-- **A conditional expectation as an integral against the conditional law of another pair.** Let
`(B, A)` and `(B₀, A₀)` have the same law, and suppose that `P[F ∘ A | m] = P[F ∘ A | σ(B)]`: for
predicting `F ∘ A`, the σ-algebra `m` is as good as `B`. Then `P[F ∘ A | m]` is the integral of `F`
against the conditional law of `A₀` given `B₀`, evaluated at `B`. -/
theorem condExp_ae_eq_integral_condDistrib_of_identDistrib {G : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Ω → β} {A : Ω → E} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [IsFiniteMeasure P]
    [IsFiniteMeasure P'] {B₀ : Ω' → β} {A₀ : Ω' → E} {F : E → G} (hB : Measurable B)
    (hA : AEMeasurable A P) (hF : StronglyMeasurable F) (hint : Integrable (fun ω => F (A ω)) P)
    (hm : P[fun ω => F (A ω) | m] =ᵐ[P] P[fun ω => F (A ω) | mβ.comap B])
    (hid : IdentDistrib (fun ω => (B ω, A ω)) (fun ω => (B₀ ω, A₀ ω)) P P') :
    P[fun ω => F (A ω) | m] =ᵐ[P] fun ω => ∫ y, F y ∂condDistrib A₀ B₀ P' (B ω) := by
  rw [← condDistrib_eq_of_map_eq hid.map_eq]
  exact hm.trans (condExp_ae_eq_integral_condDistrib hB hA hF hint)

/-- The `L²` norm of `P[F ∘ A | σ(B)]` is the `L²(P.map B)` norm of
`y ↦ ∫ F d(condDistrib A B P y)`, for any `F` with `F ∘ A` integrable. -/
theorem integral_sq_condExp_comp_eq_integral_condDistrib [IsFiniteMeasure P] {F : E → ℝ}
    (hB : Measurable B) (hA : AEMeasurable A P) (hF : Measurable F)
    (hint : Integrable (fun ω => F (A ω)) P) :
    ∫ ω, P[fun ω => F (A ω) | mβ.comap B] ω ^ 2 ∂P =
      ∫ y, (∫ x, F x ∂condDistrib A B P y) ^ 2 ∂P.map B := by
  have hψ2 : StronglyMeasurable fun y => (∫ x, F x ∂condDistrib A B P y) ^ 2 :=
    hF.stronglyMeasurable.integral_kernel.pow 2
  rw [integral_map hB.aemeasurable hψ2.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [condExp_ae_eq_integral_condDistrib hB hA hF.stronglyMeasurable hint] with ω hω
  rw [hω]

end Standard

/-- If `(B, Z)` and `(B', Z')` have the same law and `Z` is integrable, then `P[Z | σ(B)]` and
`P'[Z' | σ(B')]` have the same `L²` norm, even though they live on different probability spaces. -/
theorem integral_sq_condExp_eq_of_identDistrib [IsFiniteMeasure P] [IsFiniteMeasure P']
    {B' : Ω' → β} {Z : Ω → ℝ} {Z' : Ω' → ℝ} (hB : Measurable B) (hB' : Measurable B')
    (hZ : Integrable Z P)
    (h : IdentDistrib (fun ω => (B ω, Z ω)) (fun ω => (B' ω, Z' ω)) P P') :
    ∫ ω, P[Z | mβ.comap B] ω ^ 2 ∂P = ∫ ω, P'[Z' | mβ.comap B'] ω ^ 2 ∂P' := by
  have hZ' : Integrable Z' P' := (h.comp measurable_snd).integrable_snd hZ
  calc ∫ ω, P[Z | mβ.comap B] ω ^ 2 ∂P
      = ∫ y, (∫ x, id x ∂condDistrib Z B P y) ^ 2 ∂P.map B :=
        integral_sq_condExp_comp_eq_integral_condDistrib hB hZ.aemeasurable measurable_id hZ
    _ = ∫ y, (∫ x, id x ∂condDistrib Z' B' P' y) ^ 2 ∂P'.map B' := by
        rw [condDistrib_eq_of_map_eq h.map_eq,
          show P.map B = P'.map B' from (h.comp measurable_fst).map_eq]
    _ = ∫ ω, P'[Z' | mβ.comap B'] ω ^ 2 ∂P' :=
        (integral_sq_condExp_comp_eq_integral_condDistrib hB' hZ'.aemeasurable measurable_id
          hZ').symm

/-- **Predicting from less information.** If `(B, Z)` and `(B', Z)` have the same law, `Z` is
integrable and `σ(B) ⊆ σ(B')`, then predicting `Z` from `B` is as good as predicting it from `B'`:
the conditional expectations coincide almost surely. For square-integrable `Z` their `L²` norms
agree because the laws do (`integral_sq_condExp_eq_of_identDistrib`), and for nested `σ`-algebras
equal norms give equal conditional expectations; the general case follows by truncation. -/
theorem condExp_ae_eq_of_comap_le_of_identDistrib [IsFiniteMeasure P] {B' : Ω → β} {Z : Ω → ℝ}
    (hB : Measurable B) (hB' : Measurable B') (hle : mβ.comap B ≤ mβ.comap B')
    (hZ : Integrable Z P)
    (h : IdentDistrib (fun ω => (B ω, Z ω)) (fun ω => (B' ω, Z ω)) P P) :
    P[Z | mβ.comap B] =ᵐ[P] P[Z | mβ.comap B'] := by
  set T : ℕ → ℝ → ℝ := fun n z => max (min z n) (-n) with hT
  have hTm : ∀ n, Measurable (T n) := fun n => by fun_prop
  have hTn : ∀ n z, ‖T n z‖ ≤ n := fun n z =>
    abs_le.2 ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith [n.cast_nonneg (α := ℝ)])⟩
  have hTz : ∀ n z, ‖T n z‖ ≤ ‖z‖ := fun n z => by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    refine abs_le.2 ⟨le_max_of_le_left (le_min (neg_abs_le z) ?_), max_le (min_le_of_left_le
      (le_abs_self z)) ?_⟩ <;> linarith [norm_nonneg z, Real.norm_eq_abs z]
  have hTlim : ∀ z, Tendsto (fun n => T n z) atTop (𝓝 z) := fun z => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|z|⌉₊] with n hn
    have hz := abs_le.1 (Nat.ceil_le.1 hn)
    simp only [hT]
    rw [min_eq_left hz.2, max_eq_left hz.1]
  have hZm (n : ℕ) : AEStronglyMeasurable (fun ω => T n (Z ω)) P :=
    ((hTm n).comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
  refine condExp_ae_eq_of_dominated_convergence hB.comap_le hB'.comap_le hZm hZ.norm
    (fun n => ae_of_all _ fun ω => hTz n _) (ae_of_all _ fun ω => hTlim _) fun n => ?_
  have hL : MemLp (fun ω => T n (Z ω)) 2 P :=
    MemLp.of_bound (hZm n) n (ae_of_all _ fun ω => hTn n _)
  exact condExp_ae_eq_of_integral_sq_condExp_eq hle hB'.comap_le hL
    (integral_sq_condExp_eq_of_identDistrib hB hB' (hL.integrable one_le_two)
      (h.comp (u := fun p : β × ℝ => (p.1, T n p.2)) (by fun_prop)))

/-- **Predicting from a smaller set of cells.** Let `s : T → Ω → E` be a family of random variables
and `Z` an integrable target, and let the cells of `a : κ → T` be among those of `a' : κ → T`. If
`((s (a k))_k, Z)` and `((s (a' k))_k, Z)` have the same law, then predicting `Z` from the cells of
`a` is as good as predicting it from the cells of `a'`. -/
theorem condExp_ae_eq_of_range_subset [IsFiniteMeasure P] {T κ : Type*} {s : T → Ω → E}
    (hs : ∀ c, Measurable (s c)) {a a' : κ → T} (hsub : range a ⊆ range a') {Z : Ω → ℝ}
    (hZ : Integrable Z P)
    (hid : IdentDistrib (fun ω => (fun k => s (a k) ω, Z ω))
      (fun ω => (fun k => s (a' k) ω, Z ω)) P P) :
    P[Z | ⨆ c ∈ range a, mE.comap (s c)] =ᵐ[P] P[Z | ⨆ c ∈ range a', mE.comap (s c)] := by
  rw [← MeasurableSpace.comap_pi_range a s, ← MeasurableSpace.comap_pi_range a' s]
  refine condExp_ae_eq_of_comap_le_of_identDistrib (by fun_prop) (by fun_prop) ?_ hZ hid
  rw [MeasurableSpace.comap_pi_range a s, MeasurableSpace.comap_pi_range a' s]
  exact biSup_mono hsub

/-- **The common core of Lemmas 1.5 and 1.6 of [Panchenko, 2013, §1.4].** Let the law of the family
`(s c)_c` be invariant under a re-indexing `a : T → T` which fixes the target `t`. Let `C` be a set
of cells which contains the images under `a` of all cells other than `t`, but not `t` itself. Then
knowing the cells in `C` is as good as knowing all cells other than `t` for predicting `F (s t)`,
for every measurable `F` with `F (s t)` integrable. The variables `s c` may take values in any
measurable space. -/
theorem condExp_comp_ae_eq_compl_of_identDistrib [IsFiniteMeasure P] {T : Type*} {s : T → Ω → E}
    (hs : ∀ c, Measurable (s c)) {a : T → T}
    (hid : IdentDistrib (fun ω c => s (a c) ω) (fun ω c => s c ω) P P) {t : T} (ht : a t = t)
    {C : Set T} (hC : a '' {t}ᶜ ⊆ C) (hC' : t ∉ C) {F : E → ℝ} (hF : Measurable F)
    (hFi : Integrable (fun ω => F (s t ω)) P) :
    P[fun ω => F (s t ω) | ⨆ c ∈ C, mE.comap (s c)] =ᵐ[P]
      P[fun ω => F (s t ω) | ⨆ c ∈ ({t}ᶜ : Set T), mE.comap (s c)] := by
  have hCt : C ⊆ {t}ᶜ := fun c hc hct => hC' (hct ▸ hc)
  have hr : range (fun k : ({t}ᶜ : Set T) => a k) = a '' {t}ᶜ := by
    ext x; simp
  have key := condExp_ae_eq_of_range_subset hs (a := fun k : ({t}ᶜ : Set T) => a k)
    (a' := Subtype.val) (by rw [Subtype.range_val, hr]; exact hC.trans hCt) hFi (by
      have hu : Measurable fun ξ : T → E => ((fun k : ({t}ᶜ : Set T) => ξ k), F (ξ t)) := by
        fun_prop
      simpa only [Function.comp_def, ht] using hid.comp hu)
  rw [Subtype.range_val, hr] at key
  have hle : ⨆ c ∈ ({t}ᶜ : Set T), mE.comap (s c) ≤ mΩ := iSup₂_le fun c _ => (hs c).comap_le
  exact (TauCeti.MeasureTheory.condExp_ae_eq_of_le_of_le (biSup_mono hC) (biSup_mono hCt) hle
    key.symm).trans key

/-- **The common core of Eqs. (1.88) and (1.94) of [Panchenko, 2013, §1.4]: conditional independence
from invariance in law.** Let `(s c)_c` be a family of random variables with values in any
measurable space, `K` a set of indices and `l i ∉ K` distinct indices. Suppose that for every `i`
some re-indexing preserves the law of the family, fixes `l i` and maps all other indices into `K`.
Then the variables `s (l i)` are conditionally independent given `σ(s c : c ∈ K)`. The indices can
be natural numbers (exchangeable sequences) or the cells of an array of any dimension. -/
theorem condExp_finset_prod_comp_eq_prod_condExp_of_identDistrib [IsFiniteMeasure P] {T ι : Type*}
    {s : T → Ω → E} (hs : ∀ c, Measurable (s c)) {K : Set T} (t : Finset ι) (l : ι → T)
    (hl : InjOn l t) (hlK : ∀ i ∈ t, l i ∉ K)
    (hinv : ∀ i ∈ t, ∃ a : T → T, IdentDistrib (fun ω c => s (a c) ω) (fun ω c => s c ω) P P ∧
      a (l i) = l i ∧ a '' {l i}ᶜ ⊆ K)
    (f : ι → E → ℝ) (hf : ∀ i, Measurable (f i)) (hfb : ∀ i, ∃ C, ∀ x, |f i x| ≤ C) :
    P[fun ω => ∏ i ∈ t, f i (s (l i) ω) | ⨆ c ∈ K, mE.comap (s c)] =ᵐ[P]
      fun ω => ∏ i ∈ t, P[fun ω' => f i (s (l i) ω') | ⨆ c ∈ K, mE.comap (s c)] ω := by
  refine condExp_finset_prod_comp_eq_prod_condExp hs K t l hl hlK f hf hfb
    fun i hi K' hKK' hn => ?_
  obtain ⟨a, hid, ha, haK⟩ := hinv i hi
  have hint : Integrable (fun ω => f i (s (l i) ω)) P :=
    integrable_of_measurable_bound ((hf i).comp (hs _)) fun _ => (hfb i).choose_spec _
  exact (condExp_comp_ae_eq_compl_of_identDistrib hs hid ha (haK.trans hKK') hn (hf i) hint).trans
    (condExp_comp_ae_eq_compl_of_identDistrib hs hid ha haK (hlK i hi) (hf i) hint).symm

/-- **The conditional law given an exchangeable pair is symmetric.** If `((B, A), Y)` and
`((A, B), Y)` have the same law, then `condDistrib Y (A, B)` takes the same value at `(x, x')`
and at `(x', x)` for almost every `(x, x')` in the law of `(A, B)`. -/
theorem condDistrib_swap_ae_eq [StandardBorelSpace E] [Nonempty E] [IsFiniteMeasure P]
    {α : Type*} [MeasurableSpace α] {A B : Ω → α}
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
