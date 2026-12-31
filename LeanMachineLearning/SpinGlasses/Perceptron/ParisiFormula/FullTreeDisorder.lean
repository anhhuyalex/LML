/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.IdentDistrib
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeEnrichedModel
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The Gaussian disorder of the enriched model on the full tree

The finite-leaf enriched model of `EnrichedModel.lean` has one Gaussian disorder space for each
finite set `L` of leaves of the tree `Fin r → ℕ`. This file defines one disorder space for the whole
tree, on which the models for all `L` live together:

* `SpinGlasses.FullTreeIndex`, `SpinGlasses.FullFieldDisorder`, `SpinGlasses.FullPerturbDisorder`:
  the vertices of the tree and the Gaussian disorder indexed by them;
* `SpinGlasses.measurePreserving_restrictDisorder_prod`: the restriction to the vertices above `L`
  has the law of the finite-leaf disorder;
* `SpinGlasses.fullRandomField`, `SpinGlasses.fullLeafEnergy`: the random field and the energy of a
  spin configuration and a leaf. `SpinGlasses.enrichedField_restrict` identifies them with the
  field of the finite-leaf model;
* `SpinGlasses.enrichedLogPartition_restrict_truncatedCascadeWeight`: on this space, the
  log-partition function on `L` is a difference of two logarithms of partial sums over `L`;
* `SpinGlasses.hasGaussianLaw_fullRandomField`: the field is Gaussian, with a uniform bound for the
  variance.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

variable {r N : ℕ}

/-- Full-tree vertex index: root `none` plus `(level p, prefix of length p + 1)`. -/
abbrev FullTreeIndex (r : ℕ) : Type :=
  Option (Σ p : Fin r, Fin (p.val + 1) → ℕ)

/-- Full-tree Gaussian field disorder: one standard Gaussian vector in `ℝ^N` per tree vertex. -/
abbrev FullFieldDisorder (r N : ℕ) : Type :=
  FullTreeIndex r → Fin N → ℝ

/-- Full-tree standard Gaussian field law. -/
scoped notation "fullFieldLaw[" r ", " N "]" =>
  Measure.infinitePi fun _ : FullTreeIndex r => Measure.pi fun _ : Fin N => gaussianReal 0 1

/-- Hierarchical magnetic field at `(σ, α)` on the full tree `Fin r → ℕ`. -/
noncomputable def fullHierarchicalField (h : Fin (r + 1) → ℝ)
    (z : FullFieldDisorder r N) (x : (Fin N → ℤˣ) × (Fin r → ℕ)) : ℝ :=
  (√(h 0) • fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ z none +
    ∑ p : Fin r, (√(h p.succ - h p.castSucc) • fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ
      z (some ⟨p, Fin.take (p.val + 1) p.isLt x.2⟩)

/-- Full-tree perturbation disorder: for each `(p₁, p₂) : ℕ × ℕ`, independent standard Gaussians
indexed by `(Fin p₁ → Fin N) × FullTreeIndex r` (one tensor per tree vertex, matching OpenAI 2026,
Section 5.1, so vertex increments along the tree are independent). -/
abbrev FullPerturbDisorder (r N : ℕ) : Type :=
  ∀ p : ℕ × ℕ, ((Fin p.1 → Fin N) × FullTreeIndex r) → ℝ

/-- Full-tree standard Gaussian perturbation law. -/
scoped notation "fullPerturbLaw[" r ", " N "]" =>
  Measure.infinitePi fun p : ℕ × ℕ =>
    Measure.infinitePi fun _ : (Fin p.1 → Fin N) × FullTreeIndex r =>
      gaussianReal 0 1

/-- The law of the full-tree Gaussian disorder (field and perturbation). -/
scoped notation "fullDisorderLaw[" r ", " N "]" =>
  (Measure.prod fullFieldLaw[r, N] fullPerturbLaw[r, N])

/-- The law of the full-tree Gaussian disorder and of the pattern sequence. -/
scoped notation "fullEnrichedLaw[" r ", " N ", " ρ "]" =>
  (Measure.prod fullDisorderLaw[r, N] patternSeqLaw[ρ])

/-- Inclusion of `TreeGramIndex L` into `FullTreeIndex r`. -/
def embedTreeGramIndex {L : Finset (Fin r → ℕ)} : TreeGramIndex L → FullTreeIndex r
  | none => none
  | some ⟨p, x⟩ => some ⟨p, x.val⟩

theorem injective_embedTreeGramIndex {L : Finset (Fin r → ℕ)} :
    Function.Injective (embedTreeGramIndex (L := L)) := by
  rintro (⟨⟩ | ⟨p, x⟩) (⟨⟩ | ⟨q, y⟩) h
  · rfl
  · simp [embedTreeGramIndex] at h
  · simp [embedTreeGramIndex] at h
  · simp only [embedTreeGramIndex, Option.some.injEq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, hxy⟩ := h
    congr 2
    exact Subtype.ext (eq_of_heq hxy)

/-- Restriction of a full-tree field disorder to `FieldDisorder N L`. -/
def restrictFieldDisorder (L : Finset (Fin r → ℕ)) (z : FullFieldDisorder r N) :
    FieldDisorder N L :=
  fun ⟨k, i⟩ => z (embedTreeGramIndex k) i

theorem measurePreserving_restrictFieldDisorder (L : Finset (Fin r → ℕ)) :
    MeasurePreserving (restrictFieldDisorder (N := N) L)
      (fullFieldLaw[r, N]) (fieldLaw[N, L]) := by
  have h1 := Measure.measurePreserving_restrict_infinitePi
    (Measure.pi fun _ : Fin N => gaussianReal 0 1) (injective_embedTreeGramIndex (L := L))
  have h2 := measurePreserving_curry_symm
    (fun (_ : TreeGramIndex L) (_ : Fin N) => gaussianReal 0 1)
  exact h2.comp h1

/-- The dot product of a weighted tree vector with a function on the vertices of the full tree is
the sum of the weights along the path from the root to the leaf `α`. -/
theorem weightedTreeVec_dotProduct_embedTreeGramIndex {L : Finset (Fin r → ℕ)} (w₀ : ℝ)
    (w : Fin r → ℝ) (α : L) (z : FullTreeIndex r → ℝ) :
    (weightedTreeVec w₀ w α ⬝ᵥ fun k => z (embedTreeGramIndex k)) =
      w₀ * z none + ∑ p : Fin r, w p * z (some ⟨p, Fin.take (p.val + 1) p.isLt α.val⟩) := by
  rw [dotProduct, Fintype.sum_option, Fintype.sum_sigma]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  rw [Finset.sum_eq_single
    ⟨Fin.take (p.val + 1) p.isLt α.val, Finset.mem_image_of_mem _ α.property⟩]
  · simp [weightedTreeVec, embedTreeGramIndex]
  · intro y _ hy
    have hne : Fin.take (p.val + 1) p.isLt α.val ≠ y.val := fun h => hy (Subtype.ext h.symm)
    simp [weightedTreeVec, hne]
  · exact fun hmem => absurd (Finset.mem_univ _) hmem

/-- Compatibility of `restrictFieldDisorder`: on every `(σ, α)` with `α ∈ L`, the finite-leaf
hierarchical field evaluated at `restrictFieldDisorder L z` equals `fullHierarchicalField`. -/
theorem hierarchicalFieldVec_dotProduct_restrictFieldDisorder {L : Finset (Fin r → ℕ)}
    (h : Fin (r + 1) → ℝ) (z : FullFieldDisorder r N) (x : (Fin N → ℤˣ) × L) :
    hierarchicalFieldVec h x ⬝ᵥ restrictFieldDisorder L z =
      fullHierarchicalField h z (x.1, x.2.val) := by
  have hk := fun i => weightedTreeVec_dotProduct_embedTreeGramIndex (√(h 0))
    (fun p : Fin r => √(h p.succ - h p.castSucc)) x.2 fun k => z k i
  simp only [dotProduct, Fintype.sum_prod_type_right, hierarchicalFieldVec, restrictFieldDisorder,
    fullHierarchicalField, Pi.smul_apply, smul_eq_mul] at hk ⊢
  simp_rw [mul_right_comm _ (((x.1 _ : ℤ) : ℝ)), ← Finset.sum_mul, hk, add_mul,
    Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

/-- Restriction of a full-tree perturbation disorder to `JointPerturbDisorder N L`. -/
def restrictPerturbDisorder (L : Finset (Fin r → ℕ)) (ξ : FullPerturbDisorder r N) :
    JointPerturbDisorder N L :=
  fun p ⟨a, k⟩ => ξ p (a, embedTreeGramIndex k)

theorem measurePreserving_restrictPerturbDisorder (L : Finset (Fin r → ℕ)) :
    MeasurePreserving (restrictPerturbDisorder (N := N) L)
      (fullPerturbLaw[r, N]) (perturbLaw[N, L]) := by
  have hcoord : ∀ p : ℕ × ℕ,
      MeasurePreserving
        (fun (g : ((Fin p.1 → Fin N) × FullTreeIndex r) → ℝ)
          (q : (Fin p.1 → Fin N) × TreeGramIndex L) =>
          g (q.1, embedTreeGramIndex q.2))
        (Measure.infinitePi fun _ : (Fin p.1 → Fin N) × FullTreeIndex r =>
          gaussianReal 0 1)
        (Measure.pi fun _ : (Fin p.1 → Fin N) × TreeGramIndex L =>
          gaussianReal 0 1) := fun p =>
    Measure.measurePreserving_restrict_infinitePi (gaussianReal 0 1) (by
      rintro ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (injective_embedTreeGramIndex h.2))
  exact measurePreserving_piMap_infinitePi hcoord

/-- Restricting the field and perturbation disorder to the leaves in `L` preserves the Gaussian
laws, also jointly with any independent third component of law `μ`. -/
theorem measurePreserving_restrictDisorder_prod (L : Finset (Fin r → ℕ)) {X : Type*}
    [MeasurableSpace X] (μ : Measure X) [SFinite μ] :
    MeasurePreserving
      (fun ω : (FullFieldDisorder r N × FullPerturbDisorder r N) × X =>
        ((restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2), ω.2))
      (fullDisorderLaw[r, N].prod μ)
      (disorderLaw[N, L].prod μ) :=
  ((measurePreserving_restrictFieldDisorder L).prod
    (measurePreserving_restrictPerturbDisorder L)).prod (MeasurePreserving.id μ)

/-- Full-tree perturbation term at `(σ, α)` for mode `p = (p₁, p₂)`:
sum of the root term and the `r` vertex-increment terms along the path of `α`. -/
noncomputable def fullPerturbTerm (p : ℕ × ℕ) (ξ : FullPerturbDisorder r N)
    (x : (Fin N → ℤˣ) × (Fin r → ℕ)) : ℝ :=
  ∑ a : Fin p.1 → Fin N,
    (∏ i : Fin p.1, (√(N : ℝ))⁻¹ * ((x.1 (a i) : ℤ) : ℝ)) *
      (√(((1 : ℝ) / (r + 1 : ℝ)) ^ p.2) * ξ p (a, none) +
        ∑ q : Fin r,
          √((((q.val + 2 : ℕ) : ℝ) / (r + 1 : ℝ)) ^ p.2 -
            (((q.val + 1 : ℕ) : ℝ) / (r + 1 : ℝ)) ^ p.2) *
            ξ p (a, some ⟨q, Fin.take (q.val + 1) q.isLt x.2⟩))

/-- Compatibility of `restrictPerturbDisorder`: on every `(σ, α)` with `α ∈ L`, the finite-leaf
monomial dot product evaluated at `restrictPerturbDisorder L ξ` equals `fullPerturbTerm`. -/
theorem jointMonomialVec_dotProduct_restrictPerturbDisorder {L : Finset (Fin r → ℕ)}
    (p : ℕ × ℕ) (ξ : FullPerturbDisorder r N) (x : (Fin N → ℤˣ) × L) :
    jointMonomialVec x p ⬝ᵥ restrictPerturbDisorder L ξ p =
      fullPerturbTerm p ξ (x.1, x.2.val) := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← weightedTreeVec_dotProduct_embedTreeGramIndex _ _ x.2 fun k => ξ p (a, k), dotProduct,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

/-- Full-tree random energy at `(σ, α)` (hierarchical field plus perturbation series, without
the `log (m₀ σ) - N h_r / 2` shift and without patterns). -/
noncomputable def fullRandomField (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (ω : FullFieldDisorder r N × FullPerturbDisorder r N)
    (x : (Fin N → ℤˣ) × (Fin r → ℕ)) : ℝ :=
  fullHierarchicalField h ω.1 x + ∑' p : ℕ × ℕ, (b p * u p) * fullPerturbTerm p ω.2 x

/-- Full-tree base energy at `(σ, α)` with `n` patterns and the weights `m₀` of the spin
configurations (without cascade weight `log w_α`). -/
noncomputable def fullLeafEnergy {𝒳 : Type*} (f : (Fin N → ℤˣ) → 𝒳 → ℝ)
    (m₀ : (Fin N → ℤˣ) → ℝ) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (n : ℕ)
    (ω : (FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳))
    (x : (Fin N → ℤˣ) × (Fin r → ℕ)) : ℝ :=
  Real.log (m₀ x.1) - N * h (Fin.last r) / 2 + fullRandomField h b u ω.1 x +
    ∑ j ∈ Finset.range n, f x.1 (ω.2 j)

/-- Measurability of `fullRandomField` in `ω₁ : FullFieldDisorder r N × FullPerturbDisorder r N`. -/
theorem measurable_fullRandomField (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (x : (Fin N → ℤˣ) × (Fin r → ℕ)) :
    Measurable fun ω₁ : FullFieldDisorder r N × FullPerturbDisorder r N =>
      fullRandomField h b u ω₁ x := by
  simp only [fullRandomField, fullHierarchicalField, fullPerturbTerm, dotProduct]
  refine Measurable.add (by fun_prop) (Measurable.tsum fun m => ?_)
  fun_prop

variable {𝒳 : Type*}

/-- With the patterns `g` fixed, `fullLeafEnergy` is measurable in the disorder for any `f`. -/
theorem measurable_fullLeafEnergy_of_patterns (f : (Fin N → ℤˣ) → 𝒳 → ℝ)
    (m₀ : (Fin N → ℤˣ) → ℝ) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (n : ℕ) (g : ℕ → 𝒳)
    (x : (Fin N → ℤˣ) × (Fin r → ℕ)) :
    Measurable fun ω₁ : FullFieldDisorder r N × FullPerturbDisorder r N =>
      fullLeafEnergy f m₀ h b u n (ω₁, g) x := by
  simp only [fullLeafEnergy]
  exact (measurable_const.add (measurable_fullRandomField h b u x)).add measurable_const

/-- Measurability of `fullLeafEnergy` in `(ω₁, g)`. -/
theorem measurable_fullLeafEnergy [MeasurableSpace 𝒳] {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) (m₀ : (Fin N → ℤˣ) → ℝ) (h : Fin (r + 1) → ℝ)
    (b u : ℕ × ℕ → ℝ) (n : ℕ)
    (x : (Fin N → ℤˣ) × (Fin r → ℕ)) :
    Measurable fun ω : (FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳) =>
      fullLeafEnergy f m₀ h b u n ω x := by
  simp only [fullLeafEnergy]
  exact (measurable_const.add ((measurable_fullRandomField h b u x).comp measurable_fst)).add
    (by fun_prop)

/-- The random field of the finite-leaf model, on the restriction of the full-tree disorder to the
leaves `L`, is `fullRandomField`. -/
theorem enrichedField_restrict {L : Finset (Fin r → ℕ)} (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (ω : FullFieldDisorder r N × FullPerturbDisorder r N) (x : (Fin N → ℤˣ) × L) :
    enrichedField[h, b, u] (restrictFieldDisorder L ω.1, restrictPerturbDisorder L ω.2) x =
      fullRandomField h b u ω (x.1, x.2.val) := by
  simp only [fullRandomField, hierarchicalFieldVec_dotProduct_restrictFieldDisorder,
    smul_dotProduct, smul_eq_mul, jointMonomialVec_dotProduct_restrictPerturbDisorder]

/-- On any finite leaf set `L`, pulling back `enrichedBaseEnergy` along
`(restrictFieldDisorder L, restrictPerturbDisorder L)` gives the logarithm of the
weight of the pair, plus the random field and the shift `-N h_r / 2`. -/
theorem enrichedBaseEnergy_restrict {L : Finset (Fin r → ℕ)} (w : (Fin N → ℤˣ) × L → ℝ)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (ω : FullFieldDisorder r N × FullPerturbDisorder r N) (x : (Fin N → ℤˣ) × L) :
    enrichedBaseEnergy w h b u (restrictFieldDisorder L ω.1, restrictPerturbDisorder L ω.2) x =
      Real.log (w x) - N * h (Fin.last r) / 2 +
        fullRandomField h b u ω (x.1, x.2.val) := by
  rw [enrichedBaseEnergy, add_assoc]
  exact congrArg _ (enrichedField_restrict h b u ω x)

/-- **The Boltzmann weight of the finite-leaf model** on the restriction of the full-tree disorder
to the leaves `L`, for product weights `m₀ σ * w α`: the weight of the leaf times
`exp (fullLeafEnergy …)`. -/
theorem exp_enrichedEnergy_restrict {L : Finset (Fin r → ℕ)} (f : (Fin N → ℤˣ) → 𝒳 → ℝ)
    {m₀ : (Fin N → ℤˣ) → ℝ} {w : L → ℝ} (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (n : ℕ)
    (ω : (FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳)) (x : (Fin N → ℤˣ) × L)
    (hm₀ : 0 < m₀ x.1) (hw : 0 < w x.2) :
    Real.exp (enrichedBaseEnergy (fun x => m₀ x.1 * w x.2) h b u
        (restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2) x +
          ∑ j ∈ Finset.range n, f x.1 (ω.2 j)) =
      w x.2 * Real.exp (fullLeafEnergy f m₀ h b u n ω (x.1, x.2.val)) := by
  have hexp (y : ℝ) : w x.2 * Real.exp y = Real.exp (Real.log (w x.2) + y) := by
    rw [Real.exp_add, Real.exp_log hw]
  rw [enrichedBaseEnergy_restrict, fullLeafEnergy, Real.log_mul hm₀.ne' hw.ne', hexp]
  exact congrArg Real.exp (by ring)

/-- For fixed `L`, `enrichedLogPartition` pulled back to the full-tree disorder space equals
`log (∑ α ∈ L, w α * ∑ σ, exp (fullLeafEnergy ... (σ, α)))` for the
product weights `m₀ σ * w α` with positive factors. -/
theorem enrichedLogPartition_restrict {L : Finset (Fin r → ℕ)} (f : (Fin N → ℤˣ) → 𝒳 → ℝ)
    {m₀ : (Fin N → ℤˣ) → ℝ} (hm₀ : ∀ σ, 0 < m₀ σ) {w : L → ℝ} (hw : ∀ α : L, 0 < w α)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (n : ℕ)
    (ω : (FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳)) :
    enrichedLogPartition f (fun x => m₀ x.1 * w x.2) h b u n
        ((restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2), ω.2) =
      Real.log (∑ α : L, w α * ∑ σ : Fin N → ℤˣ,
        Real.exp (fullLeafEnergy f m₀ h b u n ω (σ, α.val))) := by
  simp only [enrichedLogPartition, exp_enrichedEnergy_restrict f h b u n ω _ (hm₀ _) (hw _),
    Fintype.sum_prod_type_right, Finset.mul_sum]

/-- **The enriched log-partition function with truncated cascade weights**, on the restriction
of the full-tree disorder to the leaves `L`: it is the log-partition function of the cascade
weights on `L` minus `log ∑_{β ∈ L} cascadeWeight(r, u_c; β)`. -/
theorem enrichedLogPartition_restrict_truncatedCascadeWeight (f : (Fin N → ℤˣ) → 𝒳 → ℝ)
    {m₀ : (Fin N → ℤˣ) → ℝ} (hm₀ : ∀ σ, 0 < m₀ σ) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    {L : Finset (Fin r → ℕ)} (hL : L.Nonempty) (n : ℕ)
    (ω : (FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳)) :
    enrichedLogPartition f configWeight[m₀, L, u_c] h b u n
      ((restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2), ω.2) =
      Real.log (∑ α ∈ L, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u n ω (σ, α))) -
      Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) := by
  have : Nonempty L := Finset.nonempty_coe_sort.2 hL
  have hS : 0 < ∑ β ∈ L, cascadeWeight(r, u_c; β) := Finset.sum_pos (fun β _ => hpos β) hL
  have hnum_pos : 0 < ∑ α ∈ L, cascadeWeight(r, u_c; α) *
      ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u n ω (σ, α)) :=
    Finset.sum_pos (fun α _ => mul_pos (hpos α)
      (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)) hL
  rw [enrichedLogPartition_restrict f hm₀ (truncatedCascadeWeight_pos hpos), ← Real.log_div
    hnum_pos.ne' hS.ne', Finset.sum_div, ← Finset.sum_coe_sort L]
  refine congrArg Real.log (Finset.sum_congr rfl fun α _ => ?_)
  rw [truncatedCascadeWeight_of_pos hS]
  ring

/-- The full-tree random field `(σ, α) ↦ fullRandomField h b u ω (σ, α)` has a Gaussian law at
every `(σ, α)`, centered, with variance at most `N h_r + K² ∑ b²`. -/
theorem hasGaussianLaw_fullRandomField (hN : N ≠ 0) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0)
    (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ}
    (hu : ∀ p, |u p| ≤ K) (x : (Fin N → ℤˣ) × (Fin r → ℕ)) :
    HasGaussianLaw (fun ω => fullRandomField h b u ω x) fullDisorderLaw[r, N] ∧
    ∫ ω, fullRandomField h b u ω x ∂fullDisorderLaw[r, N] = 0 ∧
    ∫ ω, fullRandomField h b u ω x ^ 2 ∂fullDisorderLaw[r, N] ≤
      N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 := by
  let L : Finset (Fin r → ℕ) := {x.2}
  let xL : (Fin N → ℤˣ) × L := (x.1, ⟨x.2, Finset.mem_singleton_self x.2⟩)
  obtain ⟨hG, hG0, -, hGV⟩ := hasGaussianLaw_enrichedField_add_perturb (L := L) hN h0 hm hb hb0 hu
  have hmp := (measurePreserving_restrictFieldDisorder (N := N) L).prod
    (measurePreserving_restrictPerturbDisorder (N := N) L)
  have hT : Measurable fun ω' => enrichedField[h, b, u] ω' xL := by
    refine Measurable.add ?_ ((measurable_tsum_dotProduct _).comp measurable_snd)
    simp only [dotProduct]
    fun_prop
  have hid := hmp.identDistrib_comp hT
  have hx : (fun ω' => enrichedField[h, b, u] ω' xL) ∘ Prod.map (restrictFieldDisorder L)
      (restrictPerturbDisorder L) = fun ω => fullRandomField h b u ω x :=
    funext fun ω => enrichedField_restrict h b u ω xL
  rw [hx] at hid
  refine ⟨⟨hid.aemeasurable_fst, hid.map_eq ▸ (hG.eval xL).isGaussian_map⟩,
    hid.integral_eq.trans (hG0 xL), ?_⟩
  exact ((hid.comp (u := fun y : ℝ => y ^ 2) (by fun_prop)).integral_eq).trans_le (hGV xL)

end SpinGlasses
