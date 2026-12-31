/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Embedding
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPathCalculus
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenVanishing
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIterStructure
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIterChoices
import LeanMachineLearning.ForMathlib.Data.Finset.PairwiseDisjointPigeonhole
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SiteSymmetry
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityDecoupled

/-!
# Vanishing of the iterated cavity derivatives at the decoupled endpoint
(Talagrand, Lemmas 1.11.4 and 1.11.5)

At `u = 0` the cavity path is the decoupled system: the `N` old spins form an `N`-spin system and
the last spins `ε_r` of the replicas are independent given the Gaussian `ω`.  This module
identifies `skCavityPathMean N R β q h 0` with the decoupled replica average on
`(Fin N → ℤˣ) × ℤˣ` (`integral_skCavityPath_zero_decoupled`), so the abstract vanishing lemma
`sk_cavity_deriv_zero_vanishing` applies to it.

## Main declarations

* `SpinGlasses.iteratedDerivWithin_skCavityPathMean_eq_choice_sum`: the iterated derivative as a sum
  over the choices of derivative pairs, with the old and the last spins separated.
* `SpinGlasses.skCavityPathMean_zero_vanishing`: `ν_0` of an observable
  `F(old spins) · η_V · ε_J · ∏ ε ε' · f̂(last spins)` vanishes when `2 m + r < |V|`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- The old-spin energy of the decoupled cavity system. -/
noncomputable def skCavityOldEnergy (N : ℕ) (β h : ℝ) (g' : FinPairs N → ℝ)
    (r : Fin N → ℤˣ) : ℝ :=
  (Real.sqrt (N + 1))⁻¹ * β *
    (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) + h * ∑ i : Fin N, (r i : ℝ)

/-- The defining formula of `skCavityOldEnergy`, for rewriting. -/
theorem skCavityOldEnergy_def (N : ℕ) (β h : ℝ) (g' : FinPairs N → ℝ) (r : Fin N → ℤˣ) :
    skCavityOldEnergy N β h g' r =
      (Real.sqrt (N + 1))⁻¹ * β *
      (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) + h * ∑ i : Fin N, (r i : ℝ) :=
        rfl

/-- **The decoupled endpoint of the cavity path** (Talagrand, Lemma 1.6.2): at the angle `π / 2`
the `R`-replica Gibbs average is the average over old spins and independent last spins with
energy `A(σ⁻) + ε Y`, `Y = β ω₂ √q + h`. -/
theorem integral_skCavityPath_zero_decoupled (N R : ℕ) (β q h : ℝ) (g' : FinPairs N → ℝ)
    (ω : (Fin N → ℝ) × ℝ) (G : (Fin R → Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ σ : Fin R → Fin (N + 1) → ℤˣ, G σ
        ∂(Measure.pi fun _ : Fin R =>
          Measure.count.tilted (skCavityPathEnergy N β q h (π / 2) g' ω)) =
      ∫ x : Fin R → (Fin N → ℤˣ) × ℤˣ, G (fun r => Fin.snoc (x r).1 (x r).2)
        ∂(Measure.pi fun _ : Fin R => Measure.count.tilted
          fun y : (Fin N → ℤˣ) × ℤˣ =>
            skCavityOldEnergy N β h g' y.1 + ((y.2 : ℤˣ) : ℝ) * (β * ω.2 * Real.sqrt q + h)) := by
  let e : ((Fin N → ℤˣ) × ℤˣ) ≃ (Fin (N + 1) → ℤˣ) :=
    (MeasurableEquiv.finSuccProd ℤˣ N).symm.toEquiv
  have he (x : (Fin N → ℤˣ) × ℤˣ) : e x = Fin.snoc x.1 x.2 :=
    MeasurableEquiv.finSuccProd_symm_apply N x
  rw [integral_pi_count_tilted_equiv (R := Fin R) e (skCavityPathEnergy N β q h (π / 2) g' ω)]
  have hE : (fun x : (Fin N → ℤˣ) × ℤˣ => skCavityPathEnergy N β q h (π / 2) g' ω (e x)) =
      fun x => skCavityOldEnergy N β h g' x.1 + ((x.2 : ℤˣ) : ℝ) * (β * ω.2 * Real.sqrt q + h) := by
    funext x
    simp only [skCavityPathEnergy_pi_div_two, skCavityOldEnergy_def, he, Fin.snoc_castSucc,
      Fin.snoc_last]
  rw [hE]
  simp only [he]

/-- At the decoupled endpoint, old-spin and last-spin observables factor after averaging
over their independent disorders. The old replicas still share the same old disorder. -/
theorem skCavityPathMean_zero_mul (N n : ℕ) (β q h : ℝ)
    (F : (Fin n → Fin N → ℤˣ) → ℝ) (fhat : (Fin n → ℤˣ) → ℝ) :
    skCavityPathMean N n β q h 0 (fun σ =>
      F (fun k i => σ k i.castSucc) * fhat (fun k => σ k (Fin.last N))) =
      (∫ z : ℝ, ∫ ε : Fin n → ℤˣ, fhat ε
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
          fun s : ℤˣ => (s : ℝ) * (β * z * Real.sqrt q + h)) ∂gaussianReal 0 1) *
      (∫ g' : FinPairs N → ℝ, ∫ ρ : Fin n → Fin N → ℤˣ, F ρ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (skCavityOldEnergy N β h g'))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) := by
  rw [skCavityPathMean_eq, Real.sqrt_zero, Real.arccos_zero]
  have hinner (g' : FinPairs N → ℝ) (ω : (Fin N → ℝ) × ℝ) :
      (∫ σ : Fin n → Fin (N + 1) → ℤˣ,
          F (fun k i => σ k i.castSucc) * fhat (fun k => σ k (Fin.last N))
        ∂(Measure.pi fun _ : Fin n =>
          Measure.count.tilted (skCavityPathEnergy N β q h (π / 2) g' ω))) =
      (∫ ε : Fin n → ℤˣ, fhat ε
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
          fun s : ℤˣ => ((s : ℤˣ) : ℝ) * (β * ω.2 * Real.sqrt q + h))) *
      ∫ ρ : Fin n → Fin N → ℤˣ, F ρ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
          (skCavityOldEnergy N β h g')) := by
    rw [integral_skCavityPath_zero_decoupled]
    have hprod := integral_pi_count_tilted_decoupled_prod
      (skCavityOldEnergy N β h g') (β * ω.2 * Real.sqrt q + h) F fhat
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hprod, mul_comm]
  simp_rw [hinner, integral_mul_const]
  have hz : (∫ ω : (Fin N → ℝ) × ℝ,
        ∫ ε : Fin n → ℤˣ, fhat ε
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
            fun s : ℤˣ => ((s : ℤˣ) : ℝ) * (β * ω.2 * Real.sqrt q + h))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))) =
      ∫ z : ℝ, ∫ ε : Fin n → ℤˣ, fhat ε
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
          fun s : ℤˣ => ((s : ℤˣ) : ℝ) * (β * z * Real.sqrt q + h))
        ∂gaussianReal 0 1 :=
    integral_prod_fun_snd_of_isProbabilityMeasure
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) (gaussianReal 0 1)
      (fun z : ℝ => ∫ ε : Fin n → ℤˣ, fhat ε
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
          fun s : ℤˣ => ((s : ℤˣ) : ℝ) * (β * z * Real.sqrt q + h)))
  simp_rw [hz]
  exact integral_const_mul _ _


/-- At `u = 0` the cavity path mean of a function of the old spins only is the decoupled
disorder average of its Gibbs mean (the last spin integrates out because the tilted counting
measures are probability measures). -/
theorem skCavityPathMean_zero_old (N n : ℕ) (β q h : ℝ)
    (G : (Fin n → Fin N → ℤˣ) → ℝ) :
    skCavityPathMean N n β q h 0 (fun σ => G (fun k i => σ k i.castSucc)) =
      ∫ g' : FinPairs N → ℝ, ∫ ρ : Fin n → Fin N → ℤˣ, G ρ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (skCavityOldEnergy N β h g'))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  have h1 := skCavityPathMean_zero_mul N n β q h G (fun _ => 1)
  simpa only [mul_one, integral_const, probReal_univ, smul_eq_mul, one_mul] using h1

/-- The disorder average of the Gibbs mean of the old spins commutes with finite sums. -/
theorem integral_skCavityOld_finset_sum (N n : ℕ) (β h : ℝ) {ι : Type*} (s : Finset ι)
    (G : ι → (Fin n → Fin N → ℤˣ) → ℝ) :
    ∫ g' : FinPairs N → ℝ, ∫ ρ : Fin n → Fin N → ℤˣ, ∑ i ∈ s, G i ρ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (skCavityOldEnergy N β h g'))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) =
      ∑ i ∈ s, ∫ g' : FinPairs N → ℝ, ∫ ρ : Fin n → Fin N → ℤˣ, G i ρ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (skCavityOldEnergy N β h g'))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  simpa only [one_mul] using integral_gibbs_finset_sum
    (Measure.pi fun _ : FinPairs N => gaussianReal 0 1) (skCavityOldEnergy N β h)
    (fun a => (by simp only [skCavityOldEnergy_def]; fun_prop : Measurable _).aemeasurable)
    s (fun _ => 1) G

/-- **The iterated derivative as a sum over the choices of derivative pairs.** For a product of a
function `F` of the old spins and a function `A` of the last spins, every choice `c` contributes the
truncated overlaps of its pairs to the first factor and the last spins of its pairs to the second
one. This is Lemma 1.11.3 of Talagrand with the old and the last spins separated. -/
theorem iteratedDerivWithin_skCavityPathMean_eq_choice_sum (N m n : ℕ) (β q h : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (F : (Fin n → Fin N → ℤˣ) → ℝ) (A : (Fin n → ℤˣ) → ℝ)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin m (fun t => skCavityPathMean N n β q h t (fun σ =>
      F (fun r i => σ r i.castSucc) * A (fun r => σ r (Fin.last N)))) (Set.Icc 0 1) u =
      (β ^ 2) ^ m * ∑ c, skCavityChoiceWeight m n c *
        skCavityPathMean N (skCavityIterReplicaCount m n) β q h u (fun σ =>
          (F (fun r i => σ (skCavityIterOldEmbedding m n r) i.castSucc) *
            ∏ r : Fin m, ((N + 1 : ℝ)⁻¹ *
              (∑ i : Fin N, (σ (skCavityChoiceEndpoints m n c r).1 i.castSucc : ℝ) *
                (σ (skCavityChoiceEndpoints m n c r).2 i.castSucc : ℝ)) - q)) *
          (A (fun r => σ (skCavityIterOldEmbedding m n r) (Fin.last N)) *
            ∏ r : Fin m, (σ (skCavityChoiceEndpoints m n c r).1 (Fin.last N) : ℝ) *
              (σ (skCavityChoiceEndpoints m n c r).2 (Fin.last N) : ℝ))) := by
  rw [iteratedDerivWithin_skCavityPathMean N m β q h hq n _ u hu, mul_sum]
  simp_rw [← mul_assoc]
  rw [← skCavityPathMean_finset_sum]
  congr 1
  funext σ
  rw [skCavityIterKernel_eq_choice_sum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [skCavityPathKernel, dotProduct, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin]
  ring

/-- At the decoupled endpoint, a spin-difference product vanishes if one pair is
missed by all extra spin factors, including at the critical derivative order. -/
theorem skCavityPathMean_zero_vanishing_of_missing_pair (N R : ℕ) (β q h : ℝ) {κ : Type*}
    (V : Finset κ) (pairMap : κ → Fin R × Fin R)
    (hdisj : ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
      (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
      (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2)
    (J : Finset (Fin R)) {m : ℕ} (p : Fin m → Fin R × Fin R)
    (v : κ) (hv : v ∈ V)
    (hmiss : (pairMap v).1 ∉ J ∪ univ.biUnion (fun j => {(p j).1, (p j).2}) ∧
      (pairMap v).2 ∉ J ∪ univ.biUnion (fun j => {(p j).1, (p j).2}))
    (F : (Fin R → Fin N → ℤˣ) → ℝ) (fhat : (Fin R → ℤˣ) → ℝ)
    (hfhat : ∀ (ε : Fin R → ℤˣ) (i : Fin R) (t : ℤˣ),
      i ∈ V.biUnion (fun v => {(pairMap v).1, (pairMap v).2}) →
      fhat (Function.update ε i t) = fhat ε) :
    skCavityPathMean N R β q h 0 (fun σ => F (fun r i => σ r i.castSucc) *
      (∏ w ∈ V, (((σ (pairMap w).1 (Fin.last N) : ℤˣ) : ℝ) -
        ((σ (pairMap w).2 (Fin.last N) : ℤˣ) : ℝ))) *
      (∏ j ∈ J, ((σ j (Fin.last N) : ℤˣ) : ℝ)) *
      (∏ j : Fin m, ((σ (p j).1 (Fin.last N) : ℤˣ) : ℝ) * ((σ (p j).2 (Fin.last N) : ℤˣ) : ℝ)) *
      fhat (fun r => σ r (Fin.last N))) = 0 := by
  rw [skCavityPathMean_eq, Real.sqrt_zero, Real.arccos_zero]
  have h0 : ∀ (g' : FinPairs N → ℝ) (ω : (Fin N → ℝ) × ℝ),
      ∫ σ : Fin R → Fin (N + 1) → ℤˣ, F (fun r i => σ r i.castSucc) *
        (∏ w ∈ V, (((σ (pairMap w).1 (Fin.last N) : ℤˣ) : ℝ) -
          ((σ (pairMap w).2 (Fin.last N) : ℤˣ) : ℝ))) *
        (∏ j ∈ J, ((σ j (Fin.last N) : ℤˣ) : ℝ)) *
        (∏ j : Fin m, ((σ (p j).1 (Fin.last N) : ℤˣ) : ℝ) *
          ((σ (p j).2 (Fin.last N) : ℤˣ) : ℝ)) * fhat (fun r => σ r (Fin.last N))
        ∂(Measure.pi fun _ : Fin R =>
          Measure.count.tilted (skCavityPathEnergy N β q h (π / 2) g' ω))
        = 0 := fun g' ω => by
    rw [integral_skCavityPath_zero_decoupled]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact sk_cavity_deriv_zero_vanishing_of_missing_pair
      (skCavityOldEnergy N β h g') (β * ω.2 * Real.sqrt q + h)
      V pairMap hdisj J p v hv hmiss F fhat hfhat
  simp only [h0, integral_zero]

/-- **Vanishing at the decoupled endpoint, replica form** (Talagrand, Lemmas 1.11.4, 1.11.5).
Let `F` be an observable of the old spins, `η_V = ∏_{w ∈ V} (ε_{a_w} - ε_{b_w})` a product of
spin differences over pairwise disjoint replica pairs, `ε_J` a product of last spins, `m` further
pairs `ε_a ε_b`, and `f̂` an observable of the last spins that does not depend on the replicas of
`V*`.  If `2 m + r < |V|` and `|V* ∩ J| ≤ r`, then `ν_0` of the product is `0`. -/
theorem skCavityPathMean_zero_vanishing (N R : ℕ) (β q h : ℝ) {κ : Type*}
    (V : Finset κ) (pairMap : κ → Fin R × Fin R)
    (hdisj : ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
      (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
      (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2)
    (J : Finset (Fin R)) {m r : ℕ} (p : Fin m → Fin R × Fin R)
    (hcard : (V.biUnion (fun v => {(pairMap v).1, (pairMap v).2}) ∩ J).card ≤ r)
    (hr : 2 * m + r < V.card)
    (F : (Fin R → Fin N → ℤˣ) → ℝ) (fhat : (Fin R → ℤˣ) → ℝ)
    (hfhat : ∀ (ε : Fin R → ℤˣ) (i : Fin R) (t : ℤˣ),
      i ∈ V.biUnion (fun v => {(pairMap v).1, (pairMap v).2}) →
      fhat (Function.update ε i t) = fhat ε) :
    skCavityPathMean N R β q h 0 (fun σ => F (fun r i => σ r i.castSucc) *
      (∏ w ∈ V, (((σ (pairMap w).1 (Fin.last N) : ℤˣ) : ℝ) -
        ((σ (pairMap w).2 (Fin.last N) : ℤˣ) : ℝ))) *
      (∏ j ∈ J, ((σ j (Fin.last N) : ℤˣ) : ℝ)) *
      (∏ j : Fin m, ((σ (p j).1 (Fin.last N) : ℤˣ) : ℝ) * ((σ (p j).2 (Fin.last N) : ℤˣ) : ℝ)) *
      fhat (fun r => σ r (Fin.last N))) = 0 := by
  let Jpairs : Finset (Fin R) := univ.biUnion (fun j => {(p j).1, (p j).2})
  have hcard_union := card_inter_biUnion_union_pairs_lt V
    (fun v => {(pairMap v).1, (pairMap v).2}) J p hcard hr
  obtain ⟨v, hv, hp1, hp2⟩ := exists_pair_disjoint_of_card_lt V pairMap
    (J ∪ Jpairs) hdisj hcard_union
  exact skCavityPathMean_zero_vanishing_of_missing_pair N R β q h V pairMap hdisj J p
    v hv ⟨hp1, hp2⟩ F fhat hfhat

/-- **Talagrand's Lemma 1.11.5.**  The `m`-th derivative of `u ↦ ν_u(g)` at the decoupled
endpoint `u = 0` vanishes for `g = F(old spins) · η_V · ε_J · f̂(last spins)` when
`2 m + r < |V|` and `|V* ∩ J| ≤ r`: each derivative contributes one factor
`β² ε_a ε_b (R⁻_{ab} - q)`, which adds at most two replicas to `J` and leaves a function of the
old spins. -/
theorem iteratedDerivWithin_skCavityPathMean_zero_vanishing (N m n : ℕ) (β q h : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) {κ : Type*}
    (V : Finset κ) (pairMap : κ → Fin n × Fin n)
    (hdisj : ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
      (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
      (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2)
    (J : Finset (Fin n)) {r : ℕ}
    (hcard : (V.biUnion (fun v => {(pairMap v).1, (pairMap v).2}) ∩ J).card ≤ r)
    (hr : 2 * m + r < V.card)
    (F : (Fin n → Fin N → ℤˣ) → ℝ) (fhat : (Fin n → ℤˣ) → ℝ)
    (hfhat : ∀ (ε : Fin n → ℤˣ) (i : Fin n) (t : ℤˣ),
      i ∈ V.biUnion (fun v => {(pairMap v).1, (pairMap v).2}) →
      fhat (Function.update ε i t) = fhat ε) :
    iteratedDerivWithin m (fun t => skCavityPathMean N n β q h t
      (fun σ => F (fun k i => σ k i.castSucc) *
        (∏ w ∈ V, (((σ (pairMap w).1 (Fin.last N) : ℤˣ) : ℝ) -
          ((σ (pairMap w).2 (Fin.last N) : ℤˣ) : ℝ))) *
        (∏ j ∈ J, ((σ j (Fin.last N) : ℤˣ) : ℝ)) * fhat (fun k => σ k (Fin.last N))))
      (Set.Icc 0 1) 0 = 0 := by
  let ι := skCavityIterOldEmbedding m n
  have hder := iteratedDerivWithin_skCavityPathMean_eq_choice_sum N m n β q h hq F
    (fun ε => (∏ w ∈ V, ((ε (pairMap w).1 : ℝ) - (ε (pairMap w).2 : ℝ))) *
      (∏ j ∈ J, (ε j : ℝ)) * fhat ε) 0 ⟨le_rfl, zero_le_one⟩
  simp only [← mul_assoc] at hder
  refine hder.trans (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ =>
    mul_eq_zero_of_right _ ?_))
  have key := skCavityPathMean_zero_vanishing N (skCavityIterReplicaCount m n) β q h V
    (fun v => (ι (pairMap v).1, ι (pairMap v).2))
    (fun u hu v hv huv => (hdisj u hu v hv huv).imp ι.injective.ne
      (.imp ι.injective.ne (.imp ι.injective.ne ι.injective.ne)))
    (J.map ι) (skCavityChoiceEndpoints m n c)
    ((Finset.card_biUnion_pairs_inter_map ι V pairMap J).trans_le hcard) hr
    (fun ρ => F (fun r => ρ (ι r)) * ∏ r : Fin m, ((N + 1 : ℝ)⁻¹ *
      (∑ i : Fin N, (ρ (skCavityChoiceEndpoints m n c r).1 i : ℝ) *
        (ρ (skCavityChoiceEndpoints m n c r).2 i : ℝ)) - q))
    (fun ε => fhat (fun r => ε (ι r)))
    (Finset.apply_update_comp_eq_of_mem_biUnion_pairs ι.injective V pairMap fhat hfhat)
  refine Eq.trans (congrArg (skCavityPathMean N _ β q h 0) (funext fun σ => ?_)) key
  simp only [Finset.prod_map, ι]
  ring

end SpinGlasses
