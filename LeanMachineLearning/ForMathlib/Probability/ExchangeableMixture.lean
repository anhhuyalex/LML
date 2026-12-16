/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.ProductMeasure

/-!
# Mixtures of i.i.d. sequences are exchangeable

If `ν ω` is a probability measure on `X` depending measurably on a parameter `ω`, then
`ω ↦ infinitePi (fun _ => ν ω)` is a measurable family of probability measures on `ι → X`
(`measurable_infinitePi_const`).  Each member is invariant under permutations of the coordinates
(`infinitePi_map_comp_equiv`), hence so is the mixture `P.bind (fun ω => infinitePi ...)`
(`bind_infinitePi_map_comp_equiv`): a mixture of i.i.d. sequences is exchangeable.

This is the easy half of de Finetti's theorem.  In spin glasses `ν ω` is the Gibbs measure of the
random Hamiltonian `H(ω)`, the sequence is the sequence of replicas, and the mixture is the
annealed law `𝔼 G^{⊗∞}`.

## Main declarations

* `MeasureTheory.Measure.measurable_pi_family`, `measurable_infinitePi`: measurability of the
  product of a measurable family of probability measures in the parameter, and the special
  case `measurable_pi_const`, `measurable_infinitePi_const` of a constant factor.
* `MeasureTheory.Measure.infinitePi_map_comp_equiv`: `infinitePi` of a constant family is
  invariant under `σ ↦ σ ∘ e`, `e : ι ≃ ι`; `measurePreserving_comp_equiv_infinitePi` is the
  `MeasurePreserving` form, to be combined with `MeasurePreserving.prod`.
* `MeasureTheory.Measure.indepFun_restrict_infinitePi_of_disjoint`: restrictions of an i.i.d.
  family to disjoint index sets are independent.
* `MeasureTheory.Measure.measurePreserving_prefixMap`: the case of the first `n` coordinates.
* `MeasureTheory.Measure.measurePreserving_restrict_infinitePi`: restricting an i.i.d. family
  to the image of an injective map `f : ι → κ` (`ι` finite) gives the finite product measure; this
  is the passage from infinitely many replicas to `k` replicas.
* `MeasureTheory.Measure.map_bind_eq_self`: a mixture of `T`-invariant measures is `T`-invariant.
* `MeasureTheory.Measure.bind_infinitePi_map_comp_equiv`: exchangeability of the mixture.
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

/-- The finite product of a measurable family of probability measures is measurable in the
parameter. -/
theorem measurable_pi_family [Fintype ι] {ν : ι → Ω → Measure X}
    [∀ i ω, IsProbabilityMeasure (ν i ω)] (hν : ∀ i, Measurable (ν i)) :
    Measurable fun ω => Measure.pi fun i => ν i ω := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
    isPiSystem_pi ?_
  rintro _ ⟨t, ht, rfl⟩
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => (measurable_coe (ht i (mem_univ i))).comp (hν i)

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

/-- The infinite product of a constant factor is measurable in the parameter. -/
theorem measurable_infinitePi_const {ν : Ω → Measure X} [∀ ω, IsProbabilityMeasure (ν ω)]
    (hν : Measurable ν) : Measurable fun ω => Measure.infinitePi fun _ : ι => ν ω :=
  measurable_infinitePi fun _ => hν

/-- An i.i.d. sequence is invariant in law under any permutation of the indices. -/
theorem infinitePi_map_comp_equiv (ν : Measure X) [IsProbabilityMeasure ν] (e : ι ≃ ι) :
    (Measure.infinitePi fun _ : ι => ν).map (fun σ => σ ∘ e) = Measure.infinitePi fun _ => ν := by
  have h := infinitePi_map_piCongrLeft (X := fun _ : ι => X) (fun _ => ν) e.symm
  convert h using 2
  ext σ i
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  simp

/-- Relabelling the coordinates of an i.i.d. sequence by a permutation preserves its law. -/
theorem measurePreserving_comp_equiv_infinitePi (ν : Measure X) [IsProbabilityMeasure ν]
    (e : ι ≃ ι) :
    MeasurePreserving (fun σ : ι → X => σ ∘ e) (Measure.infinitePi fun _ : ι => ν)
      (Measure.infinitePi fun _ : ι => ν) :=
  ⟨measurable_pi_iff.2 fun i => measurable_pi_apply (e i), infinitePi_map_comp_equiv ν e⟩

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

/-- **A mixture of i.i.d. sequences is exchangeable:** if `ν : Ω → Measure X` is a measurable
family of probability measures and `P` a measure on `Ω`, the law `P.bind (ω ↦ ν ω ^ ⊗ι)` of the
sequence is invariant under every permutation `σ ↦ σ ∘ e` of the indices. -/
theorem bind_infinitePi_map_comp_equiv {P : Measure Ω} {ν : Ω → Measure X}
    [∀ ω, IsProbabilityMeasure (ν ω)] (hν : Measurable ν) (e : ι ≃ ι) :
    (P.bind fun ω => Measure.infinitePi fun _ : ι => ν ω).map (fun σ => σ ∘ e) =
      P.bind fun ω => Measure.infinitePi fun _ : ι => ν ω :=
  map_bind_eq_self (measurable_infinitePi_const hν)
    (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
    fun ω => infinitePi_map_comp_equiv (ν ω) e

/-- For a measurable kernel `K`, the array `(K (σ l) (σ l'))` is a measurable function of the family
`σ`. -/
theorem _root_.MeasureTheory.measurable_array_of_uncurry {E : Type*} [MeasurableSpace E]
    {K : X → X → E} (hK : Measurable (Function.uncurry K)) :
    Measurable fun (σ : ι → X) l l' => K (σ l) (σ l') :=
  measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun l' =>
    hK.comp (f := fun σ : ι → X => (σ l, σ l'))
      ((measurable_pi_apply l).prodMk (measurable_pi_apply l'))

/-- **Arrays built from an exchangeable family are exchangeable.**  Let the law `m` of a family `σ`
be invariant under the permutation `e` of the indices, and let `F` be a map from families to arrays
that commutes with `e`.  Then the law of the array `F σ` is invariant under the simultaneous
permutation of its rows and columns by `e`. -/
theorem map_array_comp_equiv {E : Type*} [MeasurableSpace E] {m : Measure (ι → X)} {e : ι ≃ ι}
    (hm : m.map (fun σ => σ ∘ e) = m) {F : (ι → X) → ι → ι → E} (hF : Measurable F)
    (hFe : ∀ σ l l', F (σ ∘ e) l l' = F σ (e l) (e l')) :
    (m.map F).map (fun A l l' => A (e l) (e l')) = m.map F := by
  conv_rhs => rw [← hm, map_map hF (by fun_prop)]
  rw [map_map (by fun_prop) hF]
  congr 1
  ext σ l l'
  exact (hFe σ l l').symm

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
  · exact ae_all_iff.2 fun i =>
      (measurePreserving_eval_infinitePi (fun _ : ι => ν ω) i).quasiMeasurePreserving.ae hω

/-- The sequence `(g (a, c i))_i` is a measurable function of the parameter `a` and the noise
sequence `c`. -/
theorem measurable_pi_curry {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {g : α × γ → X} (hg : Measurable g) :
    Measurable fun (p : α × (ι → γ)) i => g (p.1, p.2 i) :=
  measurable_pi_iff.2 fun i => hg.comp (measurable_fst.prodMk
    ((measurable_pi_apply i).comp measurable_snd))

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
  have hF : Measurable fun p : α × (ι → γ) => (p.1, fun i => g i (p.1, p.2 i)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun i => (hg i).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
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
  have hν : Measurable fun a => ν.map fun c => g (a, c) := measurable_map_curry hg ν
  let K : Kernel α (ι → X) :=
    ⟨fun a => Measure.infinitePi fun _ : ι => ν.map fun c => g (a, c),
      measurable_infinitePi_const hν⟩
  have : IsMarkovKernel K :=
    ⟨fun a => inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))⟩
  have := map_prod_infinitePi_eq_compProd (μ := μ) (ν := ν) (g := fun _ => g) (fun _ => hg) K
    fun a => rfl
  have h2 := congrArg (Measure.map Prod.snd) this
  rw [Measure.map_map measurable_snd (by fun_prop)] at h2
  exact h2.trans (Measure.snd_compProd μ K)

/-- **Restrictions of an i.i.d. family to disjoint sets of indices are independent.**  For
injections `f : α → ι` and `g : β → ι` with disjoint ranges the sub-families
`(ω (f a))_a` and `(ω (g b))_b` of an i.i.d. family are independent. -/
theorem indepFun_restrict_infinitePi_of_disjoint {α β : Type*} (ν : Measure X)
    [IsProbabilityMeasure ν] {f : α → ι} {g : β → ι} (hfg : Disjoint (range f) (range g)) :
    IndepFun (fun (ω : ι → X) (a : α) => ω (f a)) (fun (ω : ι → X) (b : β) => ω (g b))
      (infinitePi fun _ : ι => ν) := by
  have hind : iIndep (fun i : ι => MeasurableSpace.comap (fun ω : ι → X => ω i) inferInstance)
      (infinitePi fun _ : ι => ν) :=
    iIndepFun_infinitePi (P := fun _ : ι => ν) (X := fun _ x => x) fun _ => measurable_id
  have h := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hind hfg
  rwa [← MeasurableSpace.comap_pi_range f (fun i (ω : ι → X) => ω i),
    ← MeasurableSpace.comap_pi_range g (fun i (ω : ι → X) => ω i)] at h

/-- The pair of sub-families of an i.i.d. family indexed by disjoint ranges of injections
`f : α → ι` and `g : β → ι` has the product law. -/
theorem map_infinitePi_pair_of_disjoint {α β : Type*} (ν : Measure X) [IsProbabilityMeasure ν]
    {f : α → ι} {g : β → ι} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : Disjoint (range f) (range g)) :
    (infinitePi fun _ : ι => ν).map (fun ω => (fun a => ω (f a), fun b => ω (g b))) =
      (infinitePi fun _ : α => ν).prod (infinitePi fun _ : β => ν) := by
  have hA : Measurable fun (ω : ι → X) (a : α) => ω (f a) := by fun_prop
  have hB : Measurable fun (ω : ι → X) (b : β) => ω (g b) := by fun_prop
  rw [(indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).1
      (indepFun_restrict_infinitePi_of_disjoint ν hfg),
    map_infinitePi_infinitePi_of_inj hf, map_infinitePi_infinitePi_of_inj hg]

/-- A parameter `a ~ μ` together with two sub-families, indexed by disjoint sets of an i.i.d.
family independent of `a`, are independent. -/
theorem map_prod_infinitePi_pair_of_disjoint {α β A : Type*} [MeasurableSpace A] (μ : Measure A)
    (ν : Measure X) [IsProbabilityMeasure ν] {f : α → ι} {g : β → ι}
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : Disjoint (range f) (range g)) :
    (μ.prod (infinitePi fun _ : ι => ν)).map
        (fun p => (p.1, (fun a => p.2 (f a), fun b => p.2 (g b)))) =
      μ.prod ((infinitePi fun _ : α => ν).prod (infinitePi fun _ : β => ν)) := by
  have h := Measure.map_prod_map μ (infinitePi fun _ : ι => ν) (f := id) measurable_id
    (g := fun ω : ι → X => (fun a => ω (f a), fun b => ω (g b))) (by fun_prop)
  rw [Measure.map_id, map_infinitePi_pair_of_disjoint ν hf hg hfg] at h
  exact h.symm

end MeasureTheory.Measure
