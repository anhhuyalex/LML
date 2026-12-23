/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiSum
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
public import LeanMachineLearning.ForMathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Mixtures of i.i.d. sequences are exchangeable

If `ν ω` is a probability measure on `X` depending measurably on a parameter `ω`, then
`ω ↦ infinitePi (fun _ => ν ω)` is a measurable family of probability measures on `ι → X`
(`measurable_infinitePi_const`).  Relabelling the coordinates along an injection `f : ι → κ`, for
example a permutation, maps the product over `κ` to the product over `ι`
(`measurePreserving_comp_infinitePi`), hence also the mixture `P.bind (fun ω => infinitePi ...)`
(`measurePreserving_comp_bind_infinitePi`): a mixture of i.i.d. sequences is exchangeable.

This is the easy half of de Finetti's theorem.  In spin glasses `ν ω` is the Gibbs measure of the
random Hamiltonian `H(ω)`, the sequence is the sequence of replicas, and the mixture is the
annealed law `𝔼 G^{⊗∞}`.

## Main declarations

* `MeasureTheory.Measure.measurable_infinitePi`: measurability of the infinite product of a
  measurable family of probability measures in the parameter, and the case
  `measurable_infinitePi_const` of equal factors. Finite products are in `Measure/PiSum.lean`.
* `MeasureTheory.Measure.measurable_prod_const`, `MeasureTheory.Measure.bind_prod`: the product of
  a measurable family of probability measures, or of its mixture, with a fixed measure.
* `ProbabilityTheory.exists_kernel_infinitePi`: the product of a measurable family of
  probability measures, as a Markov kernel.
* `MeasureTheory.Measure.measurePreserving_comp_infinitePi`: relabelling an i.i.d. family along an
  injection gives an i.i.d. family.
* `MeasureTheory.Measure.map_infinitePi_pair_of_disjoint`: the joint law of two restrictions of an
  independent family to disjoint index sets is the product law.
* `MeasureTheory.Measure.map_compProd_eq_bind`: the joint law of a random variable and a point
  sampled from a random measure.
* `MeasureTheory.Measure.measurePreserving_prefixMap`: the case of the first `n` coordinates.
* `MeasureTheory.Measure.measurePreserving_restrict_infinitePi`: restricting an i.i.d. family
  to the image of an injective map `f : ι → κ` (`ι` finite) gives the finite product measure; this
  is the passage from infinitely many replicas to `k` replicas.
* `MeasureTheory.Measure.map_bind_eq_self`: a mixture of `T`-invariant measures is `T`-invariant.
* `MeasureTheory.Measure.measurePreserving_comp_bind_infinitePi`: the same for the mixture, which is
  therefore exchangeable.
* `MeasureTheory.Measure.measurable_map_of_measurable_of_measurable_uncurry`,
  `MeasureTheory.Measure.ae_bind_map_iff`: measurability of a family of images, and almost
  sure properties of their mixture.
* `MeasureTheory.Measure.integral_bind_map_infinitePi_comp`: the average of an observable of a
  sample from a random measure that also depends on the randomness and only involves finitely many
  terms; `MeasureTheory.Measure.integral_bind_infinitePi_comp` is the case of the sample itself.
* `MeasureTheory.Measure.measurePreserving_array_comp`: an array built from a family in a way that
  commutes with relabelling is exchangeable if the family is.
* `MeasureTheory.Measure.map_array_bind_infinitePi_eq_of_map`: the law of an array built from a
  sample of a random measure does not depend on the names of the points.
* `MeasureTheory.Measure.ae_bind_infinitePi_forall_mem`: almost sure properties of one term hold for
  all terms of the sample.
* `MeasureTheory.Measure.measurable_pi_curry`, `MeasureTheory.Measure.measurable_map_curry`:
  measurability of the coded sequence `(g (a, c i))_i` and of the law of `g (a, ·)` in `a`.
* `MeasureTheory.Measure.map_prod_infinitePi_eq_bind`: a sequence `(g (a, c_i))_i` coded by a
  parameter `a ~ μ` and i.i.d. noise `c_i ~ ν` is a mixture of i.i.d. sequences (the form of the
  de Finetti representation).
-/

@[expose] public section

open Set ProbabilityTheory

namespace MeasureTheory.Measure

variable {ι Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- The infinite product of a measurable family of probability measures is measurable in the
parameter. -/
theorem measurable_infinitePi {ν : ι → Ω → Measure X} [∀ i ω, IsProbabilityMeasure (ν i ω)]
    (hν : ∀ i, Measurable (ν i)) : Measurable fun ω => Measure.infinitePi fun i => ν i ω := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
  intro A hA
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders _).1 hA
  have h : ∀ ω, Measure.infinitePi (fun i => ν i ω) (cylinder s S) =
      Measure.pi (fun i : s => ν i ω) S := fun ω =>
    infinitePi_cylinder (X := fun _ : ι => X) (fun i => ν i ω) hS
  simp_rw [h]
  exact (measurable_coe hS).comp (measurable_pi_family fun i : s => hν i)

/-- The finite product of a constant factor is measurable in the parameter. -/
theorem measurable_pi_const [Fintype ι] {ν : Ω → Measure X} [∀ ω, IsProbabilityMeasure (ν ω)]
    (hν : Measurable ν) : Measurable fun ω => Measure.pi fun _ : ι => ν ω :=
  measurable_pi_family fun _ => hν

/-- The product of a measurable family of probability measures with a fixed measure is
measurable. -/
theorem measurable_prod_const {A S Y : Type*} [MeasurableSpace A]
    [MeasurableSpace S] [MeasurableSpace Y] {G : A → Measure S} [∀ a, IsProbabilityMeasure (G a)]
    (hG : Measurable G) (ρ : Measure Y) [SFinite ρ] : Measurable fun a => (G a).prod ρ := by
  let κ : Kernel A S := ⟨G, hG⟩
  have : IsMarkovKernel κ := ⟨fun a => inferInstanceAs (IsProbabilityMeasure (G a))⟩
  have h : ⇑(κ ×ₖ Kernel.const A ρ) = fun a => (G a).prod ρ := funext fun a => by
    rw [Kernel.prod_apply, Kernel.const_apply]
    rfl
  exact h ▸ (κ ×ₖ Kernel.const A ρ).measurable

/-- Attaching an independent variable to a mixture of measures. -/
theorem bind_prod {A S Y : Type*} [MeasurableSpace A]
    [MeasurableSpace S] [MeasurableSpace Y] (μ : Measure A) {G : A → Measure S}
    [∀ a, IsProbabilityMeasure (G a)] (hG : Measurable G) (ρ : Measure Y) [SFinite ρ] :
    (μ.bind G).prod ρ = μ.bind fun a => (G a).prod ρ := by
  have hp : Measurable fun a => (G a).prod ρ := measurable_prod_const hG ρ
  ext s hs
  rw [Measure.prod_apply hs, Measure.lintegral_bind hG.aemeasurable
    (measurable_measure_prodMk_left hs).aemeasurable, Measure.bind_apply hs hp.aemeasurable]
  exact lintegral_congr fun a => (Measure.prod_apply hs).symm

/-- The infinite product of a constant factor is measurable in the parameter. -/
theorem measurable_infinitePi_const {ν : Ω → Measure X} [∀ ω, IsProbabilityMeasure (ν ω)]
    (hν : Measurable ν) : Measurable fun ω => Measure.infinitePi fun _ : ι => ν ω :=
  measurable_infinitePi fun _ => hν

/-- The product over `i` of probability measures `ν i ω` that depend measurably on `ω` is a Markov
kernel.  In particular the product of a family of Markov kernels is a Markov kernel. -/
theorem _root_.ProbabilityTheory.exists_kernel_infinitePi {ν : ι → Ω → Measure X}
    [∀ i ω, IsProbabilityMeasure (ν i ω)] (hν : ∀ i, Measurable (ν i)) :
    ∃ K : Kernel Ω (ι → X), IsMarkovKernel K ∧ ∀ ω, K ω = Measure.infinitePi fun i => ν i ω :=
  ⟨⟨_, measurable_infinitePi hν⟩,
    ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun i => ν i ω))⟩,
    fun _ => rfl⟩

/-- Relabelling the coordinates of an i.i.d. family along an injective map, for example a
permutation of the indices, gives an i.i.d. family with the same one-coordinate law. -/
theorem measurePreserving_comp_infinitePi {κ : Type*} (ν : Measure X) [IsProbabilityMeasure ν]
    {f : ι → κ} (hf : Function.Injective f) :
    MeasurePreserving (fun σ : κ → X => σ ∘ f) (Measure.infinitePi fun _ : κ => ν)
      (Measure.infinitePi fun _ : ι => ν) :=
  ⟨measurable_pi_iff.2 fun i => measurable_pi_apply (f i),
    map_infinitePi_infinitePi_of_inj (P := fun _ => ν) hf⟩

/-- **Finite marginals of an i.i.d. family:** restricting `infinitePi (fun _ : κ => ν)` along an
injective map `f : ι → κ` from a finite type gives `Measure.pi (fun _ : ι => ν)`.  For `f = Fin.val`
this is the law of the first `n` coordinates of an i.i.d. sequence. -/
theorem measurePreserving_restrict_infinitePi {κ : Type*} [Fintype ι] (ν : Measure X)
    [IsProbabilityMeasure ν] {f : ι → κ} (hf : Function.Injective f) :
    MeasurePreserving (fun (σ : κ → X) (i : ι) => σ (f i))
      (Measure.infinitePi fun _ : κ => ν) (Measure.pi fun _ : ι => ν) where
  measurable := measurable_pi_iff.2 fun i => measurable_pi_apply (f i)
  map_eq := by
    rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : κ => ν) hf,
      Measure.infinitePi_eq_pi]

/-- Restricting an i.i.d. sequence to its first `n` elements, indexed by `Fin n`, gives
`Measure.pi fun _ : Fin n => ν`: the case `f = Fin.val` of
`Measure.measurePreserving_restrict_infinitePi`. -/
theorem measurePreserving_prefixMap (ν : Measure X) [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (fun (seq : ℕ → X) (i : Fin n) => seq i.val)
      (Measure.infinitePi fun _ : ℕ => ν) (Measure.pi fun _ : Fin n => ν) :=
  measurePreserving_restrict_infinitePi ν Fin.val_injective

/-- A mixture of measures that are invariant under a measurable map `T` is invariant under `T`. -/
theorem map_bind_eq_self {A : Type*} [MeasurableSpace A] {P : Measure Ω} {κ : Ω → Measure A}
    (hκ : Measurable κ) {T : A → A} (hT : Measurable T) (h : ∀ ω, (κ ω).map T = κ ω) :
    (P.bind κ).map T = P.bind κ := by
  rw [map_bind hκ.aemeasurable hT.aemeasurable]
  simp_rw [h]

/-- **A mixture of i.i.d. sequences is exchangeable.** Let `ν : Ω → Measure X` be a measurable
family of probability measures and `P` a measure on `Ω`. The law `P.bind (ω ↦ ν ω ^ ⊗κ)` of a sample
from the random measure `ν`, relabelled along an injection `f : ι → κ` of the index types, is the
law of a sample indexed by `ι`. For a permutation `f` of `κ` this is exchangeability. -/
theorem measurePreserving_comp_bind_infinitePi {κ : Type*} {P : Measure Ω} {ν : Ω → Measure X}
    [∀ ω, IsProbabilityMeasure (ν ω)] (hν : Measurable ν) {f : ι → κ}
    (hf : Function.Injective f) :
    MeasurePreserving (fun σ : κ → X => σ ∘ f) (P.bind fun ω => Measure.infinitePi fun _ : κ => ν ω)
      (P.bind fun ω => Measure.infinitePi fun _ : ι => ν ω) where
  measurable := by fun_prop
  map_eq := by
    rw [map_bind (measurable_infinitePi_const hν).aemeasurable
      (Measurable.aemeasurable (by fun_prop))]
    exact congrArg _ (funext fun ω => (measurePreserving_comp_infinitePi (ν ω) hf).map_eq)

/-- **A family of images of finite measures is measurable** when the measures are measurable in
the parameter and the maps are jointly measurable in the parameter and the point. This is
`TauCeti.MeasureTheory.measurable_map_finiteMeasure_of_measurable_uncurry` along
`ω ↦ (κ ω, ω)`. -/
theorem measurable_map_of_measurable_of_measurable_uncurry {Z Y : Type*} [MeasurableSpace Z]
    [MeasurableSpace Y] {κ : Ω → Measure Z} [∀ ω, IsFiniteMeasure (κ ω)] (hκ : Measurable κ)
    {Φ : Ω → Z → Y} (hΦ : Measurable (Function.uncurry Φ)) :
    Measurable fun ω => (κ ω).map (Φ ω) :=
  (TauCeti.MeasureTheory.measurable_map_finiteMeasure_of_measurable_uncurry hΦ).comp
    ((hκ.subtype_mk (h := fun ω => inferInstanceAs (IsFiniteMeasure (κ ω)))).prodMk measurable_id)

/-- **Almost sure properties of a mixture of images.** A measurable property `p` holds for almost
every sample from the mixture `P.bind fun ω => (κ ω).map (Φ ω)` if and only if, for almost every
`ω`, it holds for `Φ ω z` for almost every sample `z` from `κ ω`. This is Mathlib's
`MeasureTheory.Measure.ae_comp_iff` for a mixture of images. -/
theorem ae_bind_map_iff {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    {P : Measure Ω} {κ : Ω → Measure Z} [∀ ω, IsFiniteMeasure (κ ω)] (hκ : Measurable κ)
    {Φ : Ω → Z → Y} (hΦ : Measurable (Function.uncurry Φ)) {p : Y → Prop}
    (hp : MeasurableSet {y | p y}) :
    (∀ᵐ y ∂(P.bind fun ω => (κ ω).map (Φ ω)), p y) ↔ ∀ᵐ ω ∂P, ∀ᵐ z ∂κ ω, p (Φ ω z) :=
  (ae_comp_iff (κ := ⟨_, measurable_map_of_measurable_of_measurable_uncurry hκ hΦ⟩) hp).trans <|
    Filter.eventually_congr <| .of_forall fun _ =>
      ae_map_iff (hΦ.comp measurable_prodMk_left).aemeasurable hp

/-- **A statistic of a mixture of images that does not depend on the sample.** If for almost every
`ω` the statistic satisfies `p (Φ ω z) = g ω` for almost every sample `z`, then under the mixture
`P.bind fun ω => (κ ω).map (Φ ω)` of images of probability measures the statistic `p` has the law
of `g` under `P`, whatever the kernel `κ` is. -/
theorem map_bind_map_eq_map_of_ae {Z Y W : Type*} [MeasurableSpace Z]
    [MeasurableSpace Y] [MeasurableSpace W]
    {P : Measure Ω} {κ : Ω → Measure Z} [∀ ω, IsProbabilityMeasure (κ ω)] (hκ : Measurable κ)
    {Φ : Ω → Z → Y} (hΦ : Measurable (Function.uncurry Φ)) {p : Y → W} (hp : Measurable p)
    {g : Ω → W} (hg : Measurable g) (h : ∀ᵐ ω ∂P, ∀ᵐ z ∂κ ω, p (Φ ω z) = g ω) :
    (P.bind fun ω => (κ ω).map (Φ ω)).map p = P.map g := by
  rw [map_bind (measurable_map_of_measurable_of_measurable_uncurry hκ hΦ).aemeasurable
    hp.aemeasurable, ← bind_dirac_eq_map P hg]
  refine bind_congr_right (h.mono fun ω hω => ?_)
  have hΦω : Measurable (Φ ω) := hΦ.comp measurable_prodMk_left
  beta_reduce
  rw [map_map hp hΦω, map_congr (f := p ∘ Φ ω) (g := fun _ => g ω) hω, map_const, measure_univ,
    one_smul]

/-- **Averages of observables of a random sample that also depend on the randomness.** Let
`(σ i)` be a sample from a random probability measure `G ω`, and let `Φ ω σ` be an observable of the
sample that may also depend on `ω`, such as an array of statistics of replicas that involves the
disorder. If `h (Φ ω σ)` only depends on finitely many terms `σ (e i)`, through a bounded function
`g ω`, then the average of `h` under the law of `Φ ω σ` is the average over `ω` of the average of
`g ω` over a sample from `G ω` indexed by `S`. -/
theorem integral_bind_map_infinitePi_comp {P : Measure Ω} {G : Ω → Measure X}
    [∀ ω, IsProbabilityMeasure (G ω)] [IsFiniteMeasure P] (hG : Measurable G) {S : Type*}
    [Fintype S] {e : S → ι} (he : Function.Injective e) {Y : Type*} [MeasurableSpace Y]
    {Φ : Ω → (ι → X) → Y} (hΦ : Measurable (Function.uncurry Φ)) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {h : Y → F} (hh : StronglyMeasurable h) {g : Ω → (S → X) → F}
    (hg : StronglyMeasurable (Function.uncurry g)) (hhg : ∀ ω σ, h (Φ ω σ) = g ω fun i => σ (e i))
    {C : ℝ} (hC : ∀ ω σ, ‖g ω σ‖ ≤ C) :
    ∫ y, h y ∂(P.bind fun ω => (infinitePi fun _ : ι => G ω).map (Φ ω)) =
      ∫ ω, ∫ σ, g ω σ ∂Measure.pi (fun _ : S => G ω) ∂P := by
  let κ : Kernel Ω (ι → X) :=
    ⟨fun ω => infinitePi fun _ : ι => G ω, measurable_infinitePi_const hG⟩
  have : IsMarkovKernel κ :=
    ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (infinitePi _))⟩
  have hbind : (P.bind fun ω => (infinitePi fun _ : ι => G ω).map (Φ ω)) =
      (P ⊗ₘ κ).map (Function.uncurry Φ) := by
    rw [compProd_eq_bind_prodMk, map_bind Kernel.measurable_map_prodMk_left.aemeasurable
      hΦ.aemeasurable]
    refine congrArg _ (funext fun ω => ?_)
    rw [map_map hΦ measurable_prodMk_left]
    rfl
  have hpre : Measurable fun x : Ω × (ι → X) => (x.1, fun i => x.2 (e i)) := by fun_prop
  have hcomp : (fun x => h (Function.uncurry Φ x)) =
      fun x : Ω × (ι → X) => g x.1 fun i => x.2 (e i) := funext fun x => hhg x.1 x.2
  rw [hbind, integral_map hΦ.aemeasurable hh.aestronglyMeasurable, hcomp,
    integral_compProd (f := fun x : Ω × (ι → X) => g x.1 fun i => x.2 (e i))
      (.of_bound ((hg.comp_measurable hpre).aestronglyMeasurable) C
      (ae_of_all _ fun x => hC _ _))]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact (measurePreserving_restrict_infinitePi (G ω) he).hasLaw.integral_comp
    (hg.comp_measurable measurable_prodMk_left).aestronglyMeasurable

/-- The average over a sample `(σ i)` from a random probability measure `G ω` of a bounded function
of the terms `σ (e i)`, where `e : S → ι` is injective and `S` is finite, is the average over `ω` of
its average over a sample from `G ω` indexed by `S`. -/
theorem integral_bind_infinitePi_comp {P : Measure Ω} {G : Ω → Measure X}
    [∀ ω, IsProbabilityMeasure (G ω)] [IsFiniteMeasure P] (hG : Measurable G) {S : Type*}
    [Fintype S] {e : S → ι} (he : Function.Injective e) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : (S → X) → F} (hg : StronglyMeasurable g) {C : ℝ}
    (hC : ∀ σ, ‖g σ‖ ≤ C) :
    ∫ σ, g (fun i => σ (e i)) ∂(P.bind fun ω => infinitePi fun _ : ι => G ω) =
      ∫ ω, ∫ σ, g σ ∂Measure.pi (fun _ : S => G ω) ∂P := by
  simpa only [map_id'] using integral_bind_map_infinitePi_comp (P := P) hG he
    (Φ := fun _ σ => σ) measurable_snd (h := fun σ : ι → X => g fun i => σ (e i))
    (hg.comp_measurable (by fun_prop)) (g := fun _ => g) (hg.comp_measurable measurable_snd)
    (fun _ _ => rfl) fun _ => hC

/-- The images under `f` of the terms of a sample from the random measure `ν` are a sample from the
image of `ν` under `f`. -/
theorem bind_infinitePi_map {Y : Type*} [MeasurableSpace Y] {P : Measure Ω} {ν : Ω → Measure X}
    [∀ ω, IsProbabilityMeasure (ν ω)] (hν : Measurable ν) {f : X → Y} (hf : Measurable f) :
    (P.bind fun ω => Measure.infinitePi fun _ : ι => (ν ω).map f) =
      (P.bind fun ω => Measure.infinitePi fun _ : ι => ν ω).map fun σ i => f (σ i) := by
  rw [map_bind (measurable_infinitePi_const hν).aemeasurable
    (Measurable.aemeasurable (by fun_prop))]
  exact congrArg _ (funext fun ω => (infinitePi_map_pi _ fun _ => hf).symm)

/-- The law of a sample from a random measure depends only on the law of the random measure. -/
theorem bind_infinitePi_eq_of_identDistrib {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {ν : Ω → Measure X} {ν' : Ω' → Measure X} [∀ ω, IsProbabilityMeasure (ν ω)]
    [∀ ω, IsProbabilityMeasure (ν' ω)] (h : ProbabilityTheory.IdentDistrib ν ν' P P') :
    (P.bind fun ω => Measure.infinitePi fun _ : ι => ν ω) =
      P'.bind fun ω => Measure.infinitePi fun _ : ι => ν' ω := by
  classical
  let s : Set (Measure X) := {μ | μ Set.univ = 1}
  have hs (μ : s) : IsProbabilityMeasure μ.val := ⟨μ.property⟩
  let J : Measure X → Measure (ι → X) := fun μ =>
    if hμ : μ ∈ s then have := hs ⟨μ, hμ⟩; infinitePi fun _ => μ else 0
  have hJm : Measurable J := Measurable.dite (f := fun μ : s => infinitePi fun _ => μ.val)
    (measurable_infinitePi_const measurable_subtypeVal) measurable_const
    (measurable_coe .univ (measurableSet_singleton 1))
  have hJ (μ : Measure X) [IsProbabilityMeasure μ] : J μ = infinitePi fun _ => μ :=
    dite_eq_left (show μ ∈ s from measure_univ)
  simp only [← hJ, Measure.bind]
  exact congrArg join (h.comp hJm).map_eq

/-- **The joint law of a random variable and a sample that depends on it.** Let the kernel `K` at
`D ω` be `κ ω`, for almost all `ω`. Choose `ω` with law `P` and then a point with law `κ ω`. The
pair of `D ω` and this point has the law `(P.map D) ⊗ₘ K`. -/
theorem map_compProd_eq_bind {Y : Type*} [MeasurableSpace Y] {P : Measure Ω} [SFinite P]
    {D : Ω → X} (hD : AEMeasurable D P) {K : Kernel X Y} [IsSFiniteKernel K] {κ : Ω → Measure Y}
    (hκ : ∀ᵐ ω ∂P, K (D ω) = κ ω) :
    P.map D ⊗ₘ K = P.bind fun ω => (κ ω).map (Prod.mk (D ω)) := by
  have hm : AEMeasurable (fun ω => (κ ω).map (Prod.mk (D ω))) P := by
    refine ((Kernel.id ×ₖ K).measurable.comp_aemeasurable hD).congr (hκ.mono fun ω hω => ?_)
    rw [Function.comp_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, hω]
  ext A hA
  rw [Measure.compProd_apply hA, Measure.bind_apply hA hm,
    lintegral_map' (Kernel.measurable_kernel_prodMk_left hA).aemeasurable hD]
  refine lintegral_congr_ae (hκ.mono fun ω hω => ?_)
  simp only [hω, Measure.map_apply measurable_prodMk_left hA]

/-- Choose `ω` with law `P` and then a point with law `κ ω`. The law of this point is the second
marginal of the joint law of the point and any random variable `D ω`. -/
theorem snd_bind_map_prodMk {Y : Type*} [MeasurableSpace Y] {P : Measure Ω} {D : Ω → X}
    (hD : AEMeasurable D P) {κ : Ω → Measure Y} (hκ : Measurable κ)
    [∀ ω, IsProbabilityMeasure (κ ω)] :
    (P.bind fun ω => (κ ω).map (Prod.mk (D ω))).map Prod.snd = P.bind κ := by
  let K : Kernel Ω Y := ⟨κ, hκ⟩
  have : IsMarkovKernel K := ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (κ ω))⟩
  have hm : AEMeasurable (fun ω => (κ ω).map (Prod.mk (D ω))) P := by
    refine ⟨_, (Kernel.deterministic hD.mk hD.measurable_mk ×ₖ K).measurable,
      hD.ae_eq_mk.mono fun ω hω => ?_⟩
    simp only [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod, hω]
    rfl
  ext A hA
  rw [Measure.map_apply measurable_snd hA, Measure.bind_apply (measurable_snd hA) hm,
    Measure.bind_apply hA hκ.aemeasurable]
  refine lintegral_congr fun ω => ?_
  rw [Measure.map_apply measurable_prodMk_left (measurable_snd hA)]
  rfl

/-- For a measurable kernel `K`, the array `(K (σ l) (σ l'))` is a measurable function of the family
`σ`. -/
theorem _root_.MeasureTheory.measurable_array_of_uncurry {E : Type*} [MeasurableSpace E]
    {K : X → X → E} (hK : Measurable (Function.uncurry K)) :
    Measurable fun (σ : ι → X) l l' => K (σ l) (σ l') :=
  measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun l' =>
    hK.comp (f := fun σ : ι → X => (σ l, σ l'))
      ((measurable_pi_apply l).prodMk (measurable_pi_apply l'))

/-- **The array of a sample does not depend on the names of the points.** Let the random measure
`G ω` on `X` be the image of the random measure `G' ω` on `Y` under a map `e`, which may depend on
`ω`, and let `K (e y) (e y') = K' y y'`. Then the array `K (σ l) (σ l')` of a sample from `G` and
the array `K' (τ l) (τ l')` of a sample from `G'` have the same law. The map `e` need not depend on
`ω` in a measurable way. -/
theorem map_array_bind_infinitePi_eq_of_map {Y E : Type*} [MeasurableSpace Y] [MeasurableSpace E]
    {P : Measure Ω} {G : Ω → Measure X} {G' : Ω → Measure Y} [∀ ω, IsProbabilityMeasure (G ω)]
    [∀ ω, IsProbabilityMeasure (G' ω)] (hG : Measurable G) (hG' : Measurable G') {K : X → X → E}
    {K' : Y → Y → E} (hK : Measurable (Function.uncurry K)) (hK' : Measurable (Function.uncurry K'))
    (h : ∀ᵐ ω ∂P, ∃ e : Y → X, Measurable e ∧ (G' ω).map e = G ω ∧
      ∀ y y', K (e y) (e y') = K' y y') :
    ((P.bind fun ω => Measure.infinitePi fun _ : ι => G ω).map fun σ l l' => K (σ l) (σ l')) =
      (P.bind fun ω => Measure.infinitePi fun _ : ι => G' ω).map fun τ l l' => K' (τ l) (τ l') := by
  rw [map_bind (measurable_infinitePi_const hG).aemeasurable
      (measurable_array_of_uncurry hK).aemeasurable,
    map_bind (measurable_infinitePi_const hG').aemeasurable
      (measurable_array_of_uncurry hK').aemeasurable]
  refine bind_congr_right (h.mono fun ω hω => ?_)
  obtain ⟨e, he, hGe, hKe⟩ := hω
  have hp := infinitePi_map_pi (fun _ : ι => G' ω) (f := fun _ => e) fun _ => he
  simp only [hGe] at hp
  beta_reduce
  rw [← hp, map_map (measurable_array_of_uncurry hK) (by fun_prop)]
  simp only [Function.comp_def, hKe]

/-- **Arrays built from an exchangeable family are exchangeable.** Let relabelling along `f : ι → κ`
map the law `m` of a family indexed by `κ` to the law `m'` of a family indexed by `ι`, and let the
arrays `F σ` and `F' σ'` be built from such families in a way that commutes with `f`. Then
relabelling rows and columns along `f` maps the law of `F σ` to the law of `F' σ'`. For a
permutation `f` and `F = F'` this says that the law of the array is exchangeable. -/
theorem measurePreserving_array_comp {κ E : Type*} [MeasurableSpace E] {m : Measure (κ → X)}
    {m' : Measure (ι → X)} {f : ι → κ} (hm : MeasurePreserving (fun σ => σ ∘ f) m m')
    {F : (κ → X) → κ → κ → E} (hF : Measurable F) {F' : (ι → X) → ι → ι → E} (hF' : Measurable F')
    (hFF' : ∀ σ l l', F' (σ ∘ f) l l' = F σ (f l) (f l')) :
    MeasurePreserving (fun A l l' => A (f l) (f l')) (m.map F) (m'.map F') where
  measurable := by fun_prop
  map_eq := by
    rw [← hm.map_eq, map_map hF' hm.measurable, map_map (by fun_prop) hF]
    congr 1
    ext σ l l'
    exact (hFF' σ l l').symm

/-- If `ν ω` is carried by the measurable set `A` for almost every `ω`, then almost surely all terms
of the sample from the random measure `ν` lie in `A`. -/
theorem ae_bind_infinitePi_forall_mem [Countable ι] {P : Measure Ω} {ν : Ω → Measure X}
    [∀ ω, IsProbabilityMeasure (ν ω)] (hν : Measurable ν) {A : Set X} (hA : MeasurableSet A)
    (h : ∀ᵐ ω ∂P, ∀ᵐ x ∂ν ω, x ∈ A) :
    ∀ᵐ σ ∂P.bind fun ω => Measure.infinitePi fun _ : ι => ν ω, ∀ i, σ i ∈ A := by
  refine Measure.ae_comp_of_ae_ae (κ := ⟨_, measurable_infinitePi_const hν⟩) ?_
    (h.mono fun ω hω => ?_)
  · simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i hA
  · exact ae_forall_infinitePi fun _ => hω

/-- The sequence `(g (a, c i))_i` is a measurable function of the parameter `a` and the noise
sequence `c`. -/
theorem measurable_pi_curry {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {g : α × γ → X} (hg : Measurable g) :
    Measurable fun (p : α × (ι → γ)) i => g (p.1, p.2 i) := by
  fun_prop

/-- The law of `c ↦ g (a, c)` under `ν` depends measurably on the parameter `a`. -/
theorem measurable_map_curry {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {g : α × γ → X} (hg : Measurable g) (ν : Measure γ) [SFinite ν] :
    Measurable fun a => ν.map fun c => g (a, c) := by
  have : (fun a => ν.map fun c => g (a, c)) = fun a => (ν.map (Prod.mk a)).map g := by
    ext a : 1
    rw [Measure.map_map hg measurable_prodMk_left]
    rfl
  rw [this]
  exact (Measure.measurable_map g hg).comp Measurable.map_prodMk_left

/-- **Coded families, jointly with the parameter.** If `a ~ μ` and `(c_i)` are i.i.d. `ν`,
independent of `a`, then `(a, (g i (a, c_i))_i)` has the law `μ ⊗ₘ K`, where `K a` is the
product, over `i`, of the laws `ν.map (g i (a, ·))`: given the parameter, the coded coordinates are
independent with these marginals. -/
theorem map_prod_infinitePi_eq_compProd {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} [SFinite μ] {ν : Measure γ} [IsProbabilityMeasure ν] {g : ι → α × γ → X}
    (hg : ∀ i, Measurable (g i)) (K : Kernel α (ι → X)) [IsSFiniteKernel K]
    (hK : ∀ a, K a = Measure.infinitePi fun i => ν.map fun c => g i (a, c)) :
    (μ.prod (Measure.infinitePi fun _ : ι => ν)).map
      (fun p => (p.1, fun i => g i (p.1, p.2 i))) = μ ⊗ₘ K := by
  have hF : Measurable fun p : α × (ι → γ) => (p.1, fun i => g i (p.1, p.2 i)) := by fun_prop
  ext S hS
  rw [Measure.map_apply hF hS, Measure.prod_apply (hF hS), Measure.compProd_apply hS]
  refine lintegral_congr fun a => ?_
  rw [hK, ← infinitePi_map_pi (μ := fun _ : ι => ν) (f := fun i c => g i (a, c))
    fun i => (hg i).comp measurable_prodMk_left, Measure.map_apply (by fun_prop)
    (measurable_prodMk_left hS)]
  rfl

/-- **Coded sequences are mixtures of i.i.d. sequences.** If `a ~ μ` and `(c_i)` are i.i.d. `ν`,
independent of `a`, then the law of `(g (a, c_i))_i` is the mixture, over `a`, of the i.i.d.
sequences with marginal `(ν.map (g (a, ·)))`. -/
theorem map_prod_infinitePi_eq_bind {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} [SFinite μ] {ν : Measure γ} [IsProbabilityMeasure ν] {g : α × γ → X}
    (hg : Measurable g) :
    (μ.prod (Measure.infinitePi fun _ : ι => ν)).map (fun p i => g (p.1, p.2 i)) =
      μ.bind fun a => Measure.infinitePi fun _ : ι => ν.map fun c => g (a, c) := by
  obtain ⟨K, _, hK⟩ := exists_kernel_infinitePi fun _ : ι => measurable_map_curry hg ν
  have := map_prod_infinitePi_eq_compProd (μ := μ) (ν := ν) (g := fun _ => g) (fun _ => hg) K hK
  have h2 := congrArg (Measure.map Prod.snd) this
  rw [Measure.map_map measurable_snd (by fun_prop)] at h2
  exact h2.trans ((Measure.snd_compProd μ K).trans (congrArg _ (funext hK)))

/-- The pair of sub-families of an independent family indexed by disjoint ranges of injections
`f : α → ι` and `g : β → ι` has the product law. -/
theorem map_infinitePi_pair_of_disjoint {α β : Type*} (ν : ι → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)] {f : α → ι} {g : β → ι} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : Disjoint (range f) (range g)) :
    (infinitePi ν).map (fun ω => (fun a => ω (f a), fun b => ω (g b))) =
      (infinitePi fun a => ν (f a)).prod (infinitePi fun b => ν (g b)) := by
  have hA : Measurable fun (ω : ι → X) (a : α) => ω (f a) := by fun_prop
  have hB : Measurable fun (ω : ι → X) (b : β) => ω (g b) := by fun_prop
  rw [(indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).1
      ((iIndepFun_infinitePi (P := ν) (X := fun _ x => x) fun _ =>
        measurable_id).indepFun_precomp_of_disjoint_range measurable_pi_apply hfg),
    map_infinitePi_infinitePi_of_inj hf, map_infinitePi_infinitePi_of_inj hg]

/-- A parameter `a ~ μ` together with two sub-families, indexed by disjoint sets of an independent
family independent of `a`, are independent. -/
theorem map_prod_infinitePi_pair_of_disjoint {α β A : Type*} [MeasurableSpace A] (μ : Measure A)
    (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)] {f : α → ι} {g : β → ι}
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : Disjoint (range f) (range g)) :
    (μ.prod (infinitePi ν)).map
        (fun p => (p.1, (fun a => p.2 (f a), fun b => p.2 (g b)))) =
      μ.prod ((infinitePi fun a => ν (f a)).prod (infinitePi fun b => ν (g b))) := by
  have h := Measure.map_prod_map μ (infinitePi ν) (f := id) measurable_id
    (g := fun ω : ι → X => (fun a => ω (f a), fun b => ω (g b))) (by fun_prop)
  rw [Measure.map_id, map_infinitePi_pair_of_disjoint ν hf hg hfg] at h
  exact h.symm

/-- **Arrays of a sample that involve the randomness.** An array `K (ω, σ l) (ω, σ l')` of a sample
`σ` from the random measure `G ω`, which may also depend on `ω`, is the array of a sample from the
random measure `(G ω).map (ω, ·)`. -/
theorem bind_map_array_infinitePi_prodMk {E : Type*} [MeasurableSpace E] {P : Measure Ω}
    {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)]
    (hG : Measurable fun ω => (G ω).map (Prod.mk ω))
    {K : Ω × X → Ω × X → E} (hK : Measurable (Function.uncurry K)) :
    (P.bind fun ω => (Measure.infinitePi fun _ : ι => G ω).map
        fun σ l l' => K (ω, σ l) (ω, σ l')) =
      (P.bind fun ω => Measure.infinitePi fun _ : ι => (G ω).map (Prod.mk ω)).map
        fun x l l' => K (x l) (x l') := by
  have hp (ω : Ω) : IsProbabilityMeasure ((G ω).map (Prod.mk ω)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2 inferInstance
  rw [Measure.map_bind (Measure.measurable_infinitePi_const hG).aemeasurable
    (measurable_array_of_uncurry hK).aemeasurable]
  refine congrArg _ (funext fun ω => ?_)
  have h := Measure.infinitePi_map_pi (fun _ : ι => G ω) (f := fun _ => Prod.mk ω)
    fun _ => measurable_prodMk_left
  rw [← h, Measure.map_map (measurable_array_of_uncurry hK) (by fun_prop)]
  rfl

end MeasureTheory.Measure
