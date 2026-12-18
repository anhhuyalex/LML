/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeEnrichedModel

/-!
# Convergence of the finite-leaf enriched model to the full cascade

This file constructs the full-tree disorder space (`FullTreeIndex`, `FullFieldDisorder`,
`FullPerturbDisorder`) and proves that for every fixed system size `N` and parameters `(t, h, u)`,
as the finite leaf set `L ⊆ Fin r → ℕ` increases to the whole tree (`L → atTop` in
`Finset (Fin r → ℕ)`):

* `SpinGlasses.tendsto_enrichedMeanLogPartition_truncatedCascadeWeight` and
  `SpinGlasses.tendsto_cascadeTruncatedMeanLogPartition`: the truncated mean log-partition
  function converges to the full-cascade mean log-partition function;
* `SpinGlasses.tendsto_integral_gibbs_replica_truncatedCascadeWeight` and
  `SpinGlasses.tendsto_cascade_integral_gibbs_replica`: the expected Gibbs average of any bounded
  observable `Φ` of finitely many replicas converges to its full-cascade value (covering the
  `h`-derivative integrand, the tree-overlap law, and all finite-replica observables of the joint
  overlap array `(R, T)`).

These convergence theorems are the bridge between the finite-state-space contact-point estimates
in `EnrichedModel.lean` / `CascadeEnrichedModel.lean` and the full-cascade Bolthausen–Sznitman
invariance (`integral_tilted_cascade_overlap_ge`, `memLp_two_and_variance_log_tsum_cascade_mul_le`)
needed for Lemma 5.2, Eq. (5.5), and Proposition 5.1 of OpenAI (2026).

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.1–5.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

section FullTreeDisorder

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

/-- Inclusion of `TreeGramIndex L` into `FullTreeIndex r`. -/
def embedTreeGramIndex {L : Finset (Fin r → ℕ)} : TreeGramIndex L → FullTreeIndex r
  | none => none
  | some ⟨p, x⟩ => some ⟨p, x.1⟩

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

/-- Compatibility of `restrictFieldDisorder`: on every `(σ, α)` with `α ∈ L`, the finite-leaf
hierarchical field evaluated at `restrictFieldDisorder L z` equals `fullHierarchicalField`. -/
theorem hierarchicalFieldVec_dotProduct_restrictFieldDisorder {L : Finset (Fin r → ℕ)}
    (h : Fin (r + 1) → ℝ) (z : FullFieldDisorder r N) (x : (Fin N → ℤˣ) × L) :
    hierarchicalFieldVec h x ⬝ᵥ restrictFieldDisorder L z =
      fullHierarchicalField h z (x.1, x.2.1) := by
  rw [dotProduct, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sigma]
  simp only [hierarchicalFieldVec, weightedTreeVec, restrictFieldDisorder, embedTreeGramIndex,
    fullHierarchicalField, dotProduct, Pi.smul_apply, smul_eq_mul]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    let xα : L.image (Fin.take (p.val + 1) p.isLt) :=
      ⟨Fin.take (p.val + 1) p.isLt x.2.1, Finset.mem_image_of_mem _ x.2.2⟩
    rw [Finset.sum_eq_single xα]
    · simp only [xα, ↓reduceIte]
    · intro y _ hy
      have hne : Fin.take (p.val + 1) p.isLt x.2.1 ≠ y.1 := fun h => hy (Subtype.ext h.symm)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ xα) hmem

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
      fullPerturbTerm p ξ (x.1, x.2.1) := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_option, Fintype.sum_sigma]
  simp only [jointMonomialVec, weightedTreeVec, restrictPerturbDisorder, embedTreeGramIndex,
    mul_assoc, ← Finset.mul_sum, ← mul_add]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  let xα : L.image (Fin.take (q.val + 1) q.isLt) :=
    ⟨Fin.take (q.val + 1) q.isLt x.2.1, Finset.mem_image_of_mem _ x.2.2⟩
  rw [Finset.sum_eq_single xα]
  · simp only [xα, ↓reduceIte]
  · intro y _ hy
    have hne : Fin.take (q.val + 1) q.isLt x.2.1 ≠ y.1 := fun h => hy (Subtype.ext h.symm)
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ xα) hmem

/-- Full-tree random energy at `(σ, α)` (hierarchical field plus perturbation series, without
the `-log(2^N) - N h_r / 2` shift and without patterns). -/
noncomputable def fullRandomField (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (ω : FullFieldDisorder r N × FullPerturbDisorder r N)
    (x : (Fin N → ℤˣ) × (Fin r → ℕ)) : ℝ :=
  fullHierarchicalField h ω.1 x + ∑' p : ℕ × ℕ, (b p * u p) * fullPerturbTerm p ω.2 x

/-- Full-tree base energy at `(σ, α)` with `n` patterns (without cascade weight `log w_α`). -/
noncomputable def fullLeafEnergy (f : ℝ → ℝ) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (n : ℕ)
    (ω : (FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → Fin N → ℝ))
    (x : (Fin N → ℤˣ) × (Fin r → ℕ)) : ℝ :=
  -Real.log (2 ^ N) - N * h (Fin.last r) / 2 + fullRandomField h b u ω.1 x +
    ∑ j ∈ Finset.range n, f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j)

/-- On any finite leaf set `L`, pulling back `enrichedBaseEnergy` along
`(restrictFieldDisorder L, restrictPerturbDisorder L)` gives `log (w α)` plus the
zero-pattern `fullLeafEnergy`. -/
theorem enrichedBaseEnergy_restrict {L : Finset (Fin r → ℕ)} (w : L → ℝ)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (ω : FullFieldDisorder r N × FullPerturbDisorder r N) (x : (Fin N → ℤˣ) × L) :
    enrichedBaseEnergy w h b u (restrictFieldDisorder L ω.1, restrictPerturbDisorder L ω.2) x =
      -Real.log (2 ^ N) + Real.log (w x.2) - N * h (Fin.last r) / 2 +
        fullRandomField h b u ω (x.1, x.2.1) := by
  simp only [enrichedBaseEnergy, fullRandomField,
    hierarchicalFieldVec_dotProduct_restrictFieldDisorder]
  have hts : (∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec x p) ⬝ᵥ
        restrictPerturbDisorder L ω.2 p) =
      ∑' p : ℕ × ℕ, (b p * u p) * fullPerturbTerm p ω.2 (x.1, x.2.1) := by
    refine tsum_congr fun p => ?_
    rw [smul_dotProduct, smul_eq_mul, jointMonomialVec_dotProduct_restrictPerturbDisorder]
  rw [hts]
  ring

/-- For fixed `L`, `enrichedLogPartition` pulled back to the full-tree disorder space equals
`log (∑ α ∈ L, w α * ∑ σ, exp (fullLeafEnergy ... (σ, α)))` whenever `w > 0`. -/
theorem enrichedLogPartition_restrict {L : Finset (Fin r → ℕ)} (f : ℝ → ℝ)
    {w : L → ℝ} (hw : ∀ α : L, 0 < w α) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (n : ℕ)
    (ω : (FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → Fin N → ℝ)) :
    enrichedLogPartition f w h b u n
        ((restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2), ω.2) =
      Real.log (∑ α : L, w α * ∑ σ : Fin N → ℤˣ,
        Real.exp (fullLeafEnergy f h b u n ω (σ, α.1))) := by
  simp only [enrichedLogPartition]
  congr 1
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [enrichedBaseEnergy_restrict, fullLeafEnergy]
  have hrew : -Real.log (2 ^ N) + Real.log (w α) - N * h (Fin.last r) / 2 +
      fullRandomField h b u ω.1 (σ, α.1) +
      ∑ j ∈ Finset.range n, f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ⬝ᵥ ω.2 j) =
      Real.log (w α) + (-Real.log (2 ^ N) - N * h (Fin.last r) / 2 +
        fullRandomField h b u ω.1 (σ, α.1) +
        ∑ j ∈ Finset.range n, f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ⬝ᵥ ω.2 j)) :=
    by ring
  rw [hrew, Real.exp_add, Real.exp_log (hw α)]

/-- The full-tree random field `(σ, α) ↦ fullRandomField h b u ω (σ, α)` has a Gaussian law at
every `(σ, α)`, centered, with variance at most `N h_r + K² ∑ b²`. -/
theorem hasGaussianLaw_fullRandomField (hN : N ≠ 0) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0)
    (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ}
    (hu : ∀ p, |u p| ≤ K) (x : (Fin N → ℤˣ) × (Fin r → ℕ)) :
    let P := (fullFieldLaw[r, N]).prod (fullPerturbLaw[r, N])
    HasGaussianLaw (fun ω => fullRandomField h b u ω x) P ∧
    ∫ ω, fullRandomField h b u ω x ∂P = 0 ∧
    ∫ ω, fullRandomField h b u ω x ^ 2 ∂P ≤ N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 := by
  intro P
  let L : Finset (Fin r → ℕ) := {x.2}
  let xL : (Fin N → ℤˣ) × L := (x.1, ⟨x.2, Finset.mem_singleton_self x.2⟩)
  have hmp : MeasurePreserving
      (fun ω : FullFieldDisorder r N × FullPerturbDisorder r N =>
        (restrictFieldDisorder L ω.1, restrictPerturbDisorder L ω.2))
      P ((fieldLaw[N, L]).prod (perturbLaw[N, L])) :=
    (measurePreserving_restrictFieldDisorder L).prod (measurePreserving_restrictPerturbDisorder L)
  obtain ⟨hG, hG0, hGV⟩ := hasGaussianLaw_enrichedField_add_perturb (L := L) hN h0 hm hb hb0 hu
  have heq : (fun ω : FullFieldDisorder r N × FullPerturbDisorder r N =>
        fullRandomField h b u ω x) =
      (fun ω' : FieldDisorder N L × JointPerturbDisorder N L =>
        hierarchicalFieldVec h xL ⬝ᵥ ω'.1 +
          ∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec xL p) ⬝ᵥ ω'.2 p) ∘
        (fun ω => (restrictFieldDisorder L ω.1, restrictPerturbDisorder L ω.2)) := by
    funext ω
    simp only [Function.comp_apply, fullRandomField,
      hierarchicalFieldVec_dotProduct_restrictFieldDisorder]
    congr 1
    refine tsum_congr fun p => ?_
    rw [smul_dotProduct, smul_eq_mul, jointMonomialVec_dotProduct_restrictPerturbDisorder]
  have hid : IdentDistrib (fun ω => fullRandomField h b u ω x)
      (fun ω' => hierarchicalFieldVec h xL ⬝ᵥ ω'.1 +
        ∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec xL p) ⬝ᵥ ω'.2 p)
      P ((fieldLaw[N, L]).prod (perturbLaw[N, L])) := by
    rw [heq]
    have hm1 : Measurable fun ω' : FieldDisorder N L × JointPerturbDisorder N L =>
        hierarchicalFieldVec h xL ⬝ᵥ ω'.1 +
          ∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec xL p) ⬝ᵥ ω'.2 p := by
      have ha : Measurable fun ω' : FieldDisorder N L × JointPerturbDisorder N L =>
          hierarchicalFieldVec h xL ⬝ᵥ ω'.1 := by
        simp only [dotProduct]
        exact (Finset.measurable_sum _ fun k _ =>
          measurable_const.mul (measurable_pi_apply k)).comp measurable_fst
      have hb' : Measurable fun ω' : FieldDisorder N L × JointPerturbDisorder N L =>
          ∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec xL p) ⬝ᵥ ω'.2 p :=
        (measurable_tsum_dotProduct (fun p : ℕ × ℕ => (b p * u p) • jointMonomialVec xL p)).comp
          measurable_snd
      exact ha.add hb'
    exact ⟨(hm1.comp hmp.measurable).aemeasurable, hm1.aemeasurable, by
      rw [← Measure.map_map hm1 hmp.measurable, hmp.map_eq]⟩
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨hid.aemeasurable_fst, hid.map_eq ▸ (hG.eval xL).isGaussian_map⟩
  · rw [hid.integral_eq]
    exact hG0 xL
  · have hsq_eq := (hid.comp (u := fun y : ℝ => y ^ 2) (by fun_prop)).integral_eq
    exact hsq_eq.trans_le (hGV xL)

end FullTreeDisorder

section Convergence

variable {r N : ℕ}

/-- Helper: pullback of `enrichedLogPartition` integral to the full-tree disorder space,
splitting off `-log ∑_{β ∈ L} cascadeWeight(r, u_c; β)`. -/
private theorem integral_enrichedLogPartition_eq_full_sub (hN : N ≠ 0)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    {L : Finset (Fin r → ℕ)} (hL : L.Nonempty) (n : ℕ) :
    let PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
    let P := ((fullFieldLaw[r, N]).prod (fullPerturbLaw[r, N])).prod PX
    ∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω
      ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) =
    (∫ ω, Real.log (∑ α ∈ L, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) ∂P) -
      Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) := by
  intro PX P
  have : Nonempty L := Finset.nonempty_coe_sort.2 hL
  have hS : 0 < ∑ β ∈ L, cascadeWeight(r, u_c; β) := Finset.sum_pos (fun β _ => hpos β) hL
  have hmp : MeasurePreserving
      (fun ω : (FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → Fin N → ℝ) =>
        ((restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2), ω.2))
      P (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) :=
    ((measurePreserving_restrictFieldDisorder L).prod
      (measurePreserving_restrictPerturbDisorder L)).prod (MeasurePreserving.id PX)
  have hmeas : Measurable fun ω' : (FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → Fin N → ℝ) => enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω' := by
    unfold enrichedLogPartition
    refine Real.measurable_log.comp (Finset.measurable_sum _ fun x _ => Real.measurable_exp.comp ?_)
    exact ((measurable_enrichedBaseEnergy _ h b u x).comp measurable_fst).add
      (Finset.measurable_sum _ fun j _ => hf.comp
        ((continuous_const.dotProduct continuous_id).measurable.comp
          ((measurable_pi_apply j).comp measurable_snd)))
  have hcomp_int := integral_map (μ := P) hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hmeas.aestronglyMeasurable)
  rw [hmp.map_eq] at hcomp_int
  rw [hcomp_int]
  have hpt : ∀ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n
      ((restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2), ω.2) =
      Real.log (∑ α ∈ L, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) -
      Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) := fun ω => by
    rw [enrichedLogPartition_restrict f (truncatedCascadeWeight_pos hpos)]
    have hrew : ∑ α : L, truncatedCascadeWeight L u_c α *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α.1)) =
        (∑ α ∈ L, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) /
        ∑ β ∈ L, cascadeWeight(r, u_c; β) := by
      rw [Finset.sum_div, ← Finset.sum_coe_sort L]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [truncatedCascadeWeight, hS, ↓reduceIte]
      ring
    have hnum_pos : 0 < ∑ α ∈ L, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)) :=
      Finset.sum_pos (fun α _ => mul_pos (hpos α)
        (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)) hL
    rw [hrew, Real.log_div hnum_pos.ne' hS.ne']
  simp_rw [hpt]
  have hint_sub : Integrable (fun ω => Real.log (∑ α ∈ L, cascadeWeight(r, u_c; α) *
      ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) -
      Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β))) P := by
    have hB0 : Integrable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) ×
        (ℕ → Fin N → ℝ) => Real.log (∑ x : (Fin N → ℤˣ) × L,
          Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω.1 x)))
        (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) := by
      have h1 := (variance_enrichedBaseEnergy_add_le hN (truncatedCascadeWeight L u_c) h0 hm
        hb hb0 hu 0).1.integrable one_le_two
      simpa only [Pi.zero_apply, add_zero] using h1.comp_fst PX
    have hi : Integrable
        (fun ω' => enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω')
        (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) :=
      integrable_log_sum_exp_add_sum_range
        (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)
        (fun x => ((measurable_enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u x).comp
          measurable_fst).aemeasurable)
        (fun j x => (hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
          ((measurable_pi_apply j).comp measurable_snd))).aemeasurable)
        (fun _ _ _ => hC _) hB0 n
    exact (hmp.integrable_comp_of_integrable hi).congr (ae_of_all _ hpt)
  have hint_num : Integrable (fun ω => Real.log (∑ α ∈ L, cascadeWeight(r, u_c; α) *
      ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)))) P :=
    (hint_sub.add (integrable_const (Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β))))).congr
      (ae_of_all _ fun _ => by simp)
  rw [integral_sub hint_num (integrable_const _), integral_const, probReal_univ, one_smul]

/-- Helper: integrability and exponential moment bound for `exp (fullLeafEnergy ... (σ, α))`. -/
private theorem integrable_and_integral_exp_fullLeafEnergy_le (hN : N ≠ 0)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (n : ℕ) (x : (Fin N → ℤˣ) × (Fin r → ℕ)) :
    let PF := fullFieldLaw[r, N]
    let PJ := fullPerturbLaw[r, N]
    let PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
    let P := (PF.prod PJ).prod PX
    let V := N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2
    Integrable (fun ω => Real.exp (fullLeafEnergy f h b u n ω x)) P ∧
    ∫ ω, Real.exp (fullLeafEnergy f h b u n ω x) ∂P ≤
      Real.exp (-Real.log (2 ^ N) - N * h (Fin.last r) / 2 + n * (C : ℝ)) *
        Real.exp (√V + V / 2) := by
  intro PF PJ PX P V
  let shift : ℝ := -Real.log (2 ^ N) - N * h (Fin.last r) / 2
  have hG := (hasGaussianLaw_fullRandomField hN h0 hm hb hb0 hu x).1
  have hV := (hasGaussianLaw_fullRandomField hN h0 hm hb hb0 hu x).2.2
  have hpat_le : ∀ y : ℕ → Fin N → ℝ,
      |∑ j ∈ Finset.range n,
        f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ y j)| ≤ n * (C : ℝ) :=
    fun y => (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ => hC _).trans <| by simp
  have h1 : Integrable (fun ω => Real.exp (fullRandomField h b u ω x)) (PF.prod PJ) := by
    simpa using integrable_exp_mul_of_hasGaussianLaw hG 1
  have hdom : Integrable (fun ω : (FullFieldDisorder r N × FullPerturbDisorder r N) ×
      (ℕ → Fin N → ℝ) =>
      Real.exp (shift + n * (C : ℝ)) * Real.exp (fullRandomField h b u ω.1 x)) P :=
    (h1.comp_fst PX).const_mul _
  have hm1 : AEMeasurable (fun ω : (FullFieldDisorder r N × FullPerturbDisorder r N) ×
      (ℕ → Fin N → ℝ) => fullRandomField h b u ω.1 x) P :=
    hG.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hm2 : Measurable fun ω : (FullFieldDisorder r N × FullPerturbDisorder r N) ×
      (ℕ → Fin N → ℝ) => ∑ j ∈ Finset.range n,
        f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j) :=
    Finset.measurable_sum _ fun j _ => hf.comp
      ((continuous_const.dotProduct continuous_id).measurable.comp
        ((measurable_pi_apply j).comp measurable_snd))
  have hint : Integrable (fun ω => Real.exp (fullLeafEnergy f h b u n ω x)) P := by
    refine hdom.mono' (Real.measurable_exp.comp_aemeasurable
      ((aemeasurable_const.add hm1).add hm2.aemeasurable)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hle := (abs_le.1 (hpat_le ω.2)).2
    simp only [fullLeafEnergy, shift]; linarith
  refine ⟨hint, ?_⟩
  have hle_int : ∫ ω, Real.exp (fullLeafEnergy f h b u n ω x) ∂P ≤
      Real.exp (shift + n * (C : ℝ)) * ∫ ω, Real.exp (fullRandomField h b u ω x) ∂(PF.prod PJ) := by
    rw [← integral_const_mul]
    have hcomp : ∫ ω, Real.exp (shift + n * (C : ℝ)) *
          Real.exp (fullRandomField h b u ω.1 x) ∂P =
        ∫ ω, Real.exp (shift + n * (C : ℝ)) * Real.exp (fullRandomField h b u ω x)
          ∂(PF.prod PJ) := by
      rw [integral_fun_fst (f := fun ω => Real.exp (shift + n * (C : ℝ)) *
        Real.exp (fullRandomField h b u ω x))]
      simp
    rw [← hcomp]
    refine integral_mono hint hdom fun ω => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hle := (abs_le.1 (hpat_le ω.2)).2
    simp only [fullLeafEnergy, shift]; linarith
  exact hle_int.trans (mul_le_mul_of_nonneg_left (hG.integral_exp_le hV) (Real.exp_pos _).le)

/-- **Convergence of `enrichedMeanLogPartition` to the full-cascade mean log-partition function**
for a fixed cascade realization `u_c` with positive summable weights `∑_α v_α = 1`:
as `L → atTop` in `Finset (Fin r → ℕ)`,
`enrichedMeanLogPartition f (truncatedCascadeWeight L u_c) b t h u` converges to the full-cascade
mean log-partition function `∫ n, ∫ ω, log (∑' α, v_α ∑_σ exp (fullLeafEnergy ...)) ∂P ∂Po(N t)`. -/
theorem tendsto_enrichedMeanLogPartition_truncatedCascadeWeight
    (hN : N ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (t : ℝ)
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u_c; α)) 1) :
    let PF := fullFieldLaw[r, N]
    let PJ := fullPerturbLaw[r, N]
    let PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
    let P := (PF.prod PJ).prod PX
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h u)
      atTop (𝓝 (∫ n : ℕ, ∫ ω, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)))
        ∂P ∂poissonMeasure (N * t).toNNReal)) := by
  intro PF PJ PX P
  have hG : ∀ x, HasGaussianLaw (fun ω => fullRandomField h b u ω x) (PF.prod PJ) := fun x =>
    (hasGaussianLaw_fullRandomField hN h0 hm hb hb0 hu x).1
  have hlim_n : ∀ n : ℕ,
      Tendsto (fun L : Finset (Fin r → ℕ) =>
          ∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω
            ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX))
        atTop (𝓝 (∫ ω, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) ∂P)) := by
    intro n
    set V := N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2
    let shift : ℝ := -Real.log (2 ^ N) - N * h (Fin.last r) / 2
    have hexp := fun α σ =>
      integrable_and_integral_exp_fullLeafEnergy_le hN hf hC h0 hm hb hb0 hu n (σ, α)
    have hint_f : ∀ α : Fin r → ℕ, Integrable (fun ω => cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) P := fun α =>
      (integrable_finsetSum _ fun σ _ => (hexp α σ).1).const_mul _
    have hsumm : Summable fun α : Fin r → ℕ => ∫ ω, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)) ∂P := by
      let B : ℝ := ∑ _σ : Fin N → ℤˣ,
        Real.exp (shift + n * (C : ℝ)) * Real.exp (√V + V / 2)
      refine .of_nonneg_of_le
        (fun α => integral_nonneg fun ω => mul_nonneg (hpos α).le
          (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))
        (fun α => ?_) (hsum.summable.mul_right B)
      rw [integral_const_mul, integral_finsetSum _ fun σ _ => (hexp α σ).1]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun σ _ => (hexp α σ).2) (hpos α).le
    have hlog0 : Integrable (fun ω => Real.log (cascadeWeight(r, u_c; fun _ => 0) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, fun _ => 0)))) P := by
      have hposS : ∀ ω, 0 < ∑ σ : Fin N → ℤˣ,
          Real.exp (fullLeafEnergy f h b u n ω (σ, fun _ => 0)) := fun ω =>
        Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
      simp_rw [Real.log_mul (hpos _).ne' (hposS _).ne']
      refine (integrable_const _).add (integrable_log_sum_exp fun σ => ?_)
      have h1 : Integrable (fun ω : (FullFieldDisorder r N × FullPerturbDisorder r N) ×
          (ℕ → Fin N → ℝ) => fullRandomField h b u ω.1 (σ, fun _ => 0)) P :=
        (hG (σ, fun _ => 0)).integrable.comp_fst PX
      have h2 : Integrable (fun ω : (FullFieldDisorder r N × FullPerturbDisorder r N) ×
          (ℕ → Fin N → ℝ) => ∑ j ∈ Finset.range n,
            f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ⬝ᵥ ω.2 j)) P :=
        Integrable.of_bound
          (Finset.measurable_sum _ fun j _ => hf.comp
            ((continuous_const.dotProduct continuous_id).measurable.comp
              ((measurable_pi_apply j).comp measurable_snd))).aestronglyMeasurable
          (n * (C : ℝ)) (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs]
            exact (Finset.abs_sum_le_sum_abs _ _).trans <|
              (Finset.sum_le_sum fun j _ => hC _).trans <| by simp)
      exact ((integrable_const shift).add h1).add h2
    have htsum_lim := (integrable_log_tsum_and_tendsto_integral_log_sum (a₀ := fun _ : Fin r => 0)
      (fun α => ae_of_all _ fun ω => mul_nonneg (hpos α).le
        (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))
      hint_f hsumm
      (ae_of_all _ fun ω => mul_pos (hpos _)
        (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty))
      hlog0).2
    have hlogS : Tendsto
        (fun L : Finset (Fin r → ℕ) => Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)))
        atTop (𝓝 0) := by
      simpa [Real.log_one] using hsum.log one_ne_zero
    have hsub_lim := htsum_lim.sub hlogS
    rw [sub_zero] at hsub_lim
    refine hsub_lim.congr' ?_
    filter_upwards [eventually_ge_atTop ({(fun _ : Fin r => (0 : ℕ))} : Finset (Fin r → ℕ))]
      with L hL
    exact (integral_enrichedLogPartition_eq_full_sub hN hf hC h0 hm hb hb0 hu hpos
      ⟨fun _ => 0, Finset.singleton_subset_iff.1 hL⟩ n).symm
  have hbound : ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ᵐ n ∂poissonMeasure (N * t).toNNReal,
      ‖∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω
          ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)‖ ≤
        ((3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2) + (C : ℝ) * n := by
    filter_upwards [eventually_ge_atTop ({(fun _ : Fin r => (0 : ℕ))} : Finset (Fin r → ℕ))]
      with L hL
    have : Nonempty L := ⟨⟨fun _ => 0, Finset.singleton_subset_iff.1 hL⟩⟩
    refine ae_of_all _ fun n => ?_
    rw [Real.norm_eq_abs]
    have h0b := abs_enrichedMeanLogPartition_le_of_prob (L := L) hN hf hC
      (truncatedCascadeWeight_pos hpos) (sum_truncatedCascadeWeight u_c) h0 hm hb hb0 hu le_rfl
    simp only [enrichedMeanLogPartition, mul_zero, Real.toNNReal_zero, poissonMeasure_zero,
      integral_dirac, zero_add] at h0b
    have hstep : ∀ k : ℕ,
        |∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u (k + 1) ω
            ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) -
          ∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u k ω
            ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)| ≤ C := fun k => by
      have hB0 : Integrable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) ×
          (ℕ → Fin N → ℝ) => Real.log (∑ x : (Fin N → ℤˣ) × L,
            Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω.1 x)))
          (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) := by
        have h1 := (variance_enrichedBaseEnergy_add_le hN (truncatedCascadeWeight L u_c) h0 hm
          hb hb0 hu 0).1.integrable one_le_two
        simpa only [Pi.zero_apply, add_zero] using h1.comp_fst PX
      exact abs_integral_log_sum_exp_add_sum_range_succ_sub_le
        (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)
        (fun x => ((measurable_enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u x).comp
          measurable_fst).aemeasurable)
        (fun j x => (hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
          ((measurable_pi_apply j).comp measurable_snd))).aemeasurable)
        hB0 (fun _ _ _ => hC _) k
    have hdiff : |∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω
          ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) -
        ∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω
          ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)| ≤ (C : ℝ) * n := by
      induction n with
      | zero => simp
      | succ k ih =>
        have htri := abs_sub_le
          (∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u (k + 1) ω
            ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX))
          (∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u k ω
            ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX))
          (∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω
            ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX))
        push_cast
        linarith [htri, hstep k, ih]
    have htri0 := abs_sub_abs_le_abs_sub
      (∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω
        ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX))
      (∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω
        ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX))
    linarith [h0b, hdiff, htri0]
  have hdom_int : Integrable (fun n : ℕ =>
      ((3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2) + (C : ℝ) * n)
      (poissonMeasure (N * t).toNNReal) :=
    (integrable_const _).add ((integrable_natCast_poissonMeasure _).const_mul (C : ℝ))
  exact tendsto_integral_filter_of_dominated_convergence
    (fun n : ℕ => ((3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2) + (C : ℝ) * n)
    (Eventually.of_forall fun _ => .of_discrete) hbound hdom_int (ae_of_all _ hlim_n)

/-- **Convergence of `cascadeTruncatedMeanLogPartition` to the full-cascade mean log-partition
function** as `L → atTop` in `Finset (Fin r → ℕ)`. -/
theorem tendsto_cascadeTruncatedMeanLogPartition
    (hN : N ≠ 0) {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {t : ℝ} (ht : 0 ≤ t) :
    let PF := fullFieldLaw[r, N]
    let PJ := fullPerturbLaw[r, N]
    let PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
    let P := (PF.prod PJ).prod PX
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        cascadeTruncatedMeanLogPartition (N := N) ζ L f b t h u)
      atTop (𝓝 (∫ u_c, ∫ n : ℕ, ∫ ω, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)))
        ∂P ∂poissonMeasure (N * t).toNNReal ∂cascadeLaw(ζ))) := by
  intro PF PJ PX P
  set M := (C : ℝ) * N * t + (3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2
  have hbound : ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ᵐ u_c ∂cascadeLaw(ζ),
      ‖enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h u‖ ≤ M := by
    filter_upwards [eventually_ge_atTop ({(fun _ : Fin r => (0 : ℕ))} : Finset (Fin r → ℕ))]
      with L hL
    have : Nonempty L := ⟨⟨fun _ => 0, Finset.singleton_subset_iff.1 hL⟩⟩
    filter_upwards [ae_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono (HasLaw.id (μ := cascadeLaw(ζ)))]
      with u_c ⟨hpos, _⟩
    rw [Real.norm_eq_abs]
    exact abs_enrichedMeanLogPartition_le_of_prob hN hf hC (truncatedCascadeWeight_pos hpos)
      (sum_truncatedCascadeWeight u_c) h0 hm hb hb0 hu ht
  have hlim : ∀ᵐ u_c ∂cascadeLaw(ζ),
      Tendsto (fun L : Finset (Fin r → ℕ) =>
          enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h u)
        atTop (𝓝 (∫ n : ℕ, ∫ ω, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)))
        ∂P ∂poissonMeasure (N * t).toNNReal)) := by
    filter_upwards [ae_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono (HasLaw.id (μ := cascadeLaw(ζ)))]
      with u_c ⟨hpos, hsum⟩
    exact tendsto_enrichedMeanLogPartition_truncatedCascadeWeight hN hf hC h0 hm hb hb0 hu t
      hpos hsum
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Eventually.of_forall fun L =>
      (measurable_enrichedMeanLogPartition_truncatedCascadeWeight L hf b t h u
        ).aestronglyMeasurable)
    hbound (integrable_const M) hlim

/-- Helper: pullback of a finite-`L` Gibbs replica average to the full-tree disorder space. -/
private theorem integral_gibbs_replica_eq_full_truncated
    {J : Type*} [Fintype J]
    {f : ℝ → ℝ} (hf : Measurable f)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (n : ℕ)
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (Φ : (J → (Fin N → ℤˣ) × (Fin r → ℕ)) → ℝ)
    {L : Finset (Fin r → ℕ)} (hL : L.Nonempty) :
    let PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
    let P := ((fullFieldLaw[r, N]).prod (fullPerturbLaw[r, N])).prod PX
    let g : ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → Fin N → ℝ)) →
        (Fin N → ℤˣ) × (Fin r → ℕ) → ℝ :=
      fun ω x => cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f h b u n ω x)
    ∫ ω, ∫ τ : J → (Fin N → ℤˣ) × L, Φ (fun j => ((τ j).1, (τ j).2.1))
        ∂(Measure.pi fun _ : J => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
          enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω.1 x +
            ∑ j ∈ Finset.range n,
              f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j))
        ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) =
    ∫ ω, ∑' τ : J → (Fin N → ℤˣ) × (Fin r → ℕ),
        (∏ j : J, if τ j ∈ (Finset.univ ×ˢ L) then
            g ω (τ j) / ∑ x ∈ (Finset.univ ×ˢ L), g ω x else 0) * Φ τ ∂P := by
  classical
  intro PX P g
  have : Nonempty L := Finset.nonempty_coe_sort.2 hL
  have hS : 0 < ∑ β ∈ L, cascadeWeight(r, u_c; β) := Finset.sum_pos (fun β _ => hpos β) hL
  have hmp : MeasurePreserving
      (fun ω : (FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → Fin N → ℝ) =>
        ((restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2), ω.2))
      P (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) :=
    ((measurePreserving_restrictFieldDisorder L).prod
      (measurePreserving_restrictPerturbDisorder L)).prod (MeasurePreserving.id PX)
  have hmeas : Measurable fun ω' : (FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → Fin N → ℝ) =>
      ∫ τ : J → (Fin N → ℤˣ) × L, Φ (fun j => ((τ j).1, (τ j).2.1))
        ∂(Measure.pi fun _ : J => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
          enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω'.1 x +
            ∑ j ∈ Finset.range n,
              f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω'.2 j)) := by
    have hrew_m : ∀ ω' : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ),
        (∫ τ : J → (Fin N → ℤˣ) × L, Φ (fun j => ((τ j).1, (τ j).2.1))
          ∂(Measure.pi fun _ : J => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
            enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω'.1 x +
              ∑ j ∈ Finset.range n,
                f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω'.2 j))) =
        ∑ τ : J → (Fin N → ℤˣ) × L,
          (∏ j : J, Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω'.1 (τ j) +
              ∑ k ∈ Finset.range n,
                f ((fun i : Fin N => (√(N : ℝ))⁻¹ * (((τ j).1 i : ℤ) : ℝ)) ⬝ᵥ ω'.2 k)) /
            ∑ x : (Fin N → ℤˣ) × L,
              Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω'.1 x +
                ∑ k ∈ Finset.range n,
                  f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω'.2 k))) *
            Φ (fun j => ((τ j).1, (τ j).2.1)) := fun ω' => integral_pi_count_tilted _ _
    simp_rw [hrew_m]
    refine Finset.measurable_sum _ fun τ _ => (Finset.measurable_prod _ fun j _ => ?_).mul
      measurable_const
    refine (Real.measurable_exp.comp ?_).div (Finset.measurable_sum _ fun x _ =>
      Real.measurable_exp.comp ?_)
    · exact ((measurable_enrichedBaseEnergy _ h b u (τ j)).comp measurable_fst).add
        (Finset.measurable_sum _ fun k _ => hf.comp
          ((continuous_const.dotProduct continuous_id).measurable.comp
            ((measurable_pi_apply k).comp measurable_snd)))
    · exact ((measurable_enrichedBaseEnergy _ h b u x).comp measurable_fst).add
        (Finset.measurable_sum _ fun k _ => hf.comp
          ((continuous_const.dotProduct continuous_id).measurable.comp
            ((measurable_pi_apply k).comp measurable_snd)))
  have hcomp := integral_map (μ := P) hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hmeas.aestronglyMeasurable)
  rw [hmp.map_eq] at hcomp
  rw [hcomp]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have htilted_eq : ∀ x : (Fin N → ℤˣ) × L,
      Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u
        (restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2) x +
          ∑ j ∈ Finset.range n,
            f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j)) =
      g ω (x.1, x.2.1) / ∑ β ∈ L, cascadeWeight(r, u_c; β) := fun x => by
    rw [enrichedBaseEnergy_restrict]
    have hrew : -Real.log (2 ^ N) + Real.log (truncatedCascadeWeight L u_c x.2) -
        N * h (Fin.last r) / 2 + fullRandomField h b u ω.1 (x.1, x.2.1) +
        ∑ j ∈ Finset.range n,
          f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j) =
        Real.log (truncatedCascadeWeight L u_c x.2) +
          fullLeafEnergy f h b u n ω (x.1, x.2.1) := by
      simp only [fullLeafEnergy]; ring
    rw [hrew, Real.exp_add, Real.exp_log (truncatedCascadeWeight_pos hpos x.2)]
    simp only [truncatedCascadeWeight, hS, ↓reduceIte, g]
    ring
  have hZ_eq : ∑ x : (Fin N → ℤˣ) × L,
      Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u
        (restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2) x +
          ∑ j ∈ Finset.range n,
            f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j)) =
      (∑ x ∈ (Finset.univ ×ˢ L), g ω x) / ∑ β ∈ L, cascadeWeight(r, u_c; β) := by
    simp_rw [htilted_eq, ← Finset.sum_div]
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_product]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_coe_sort L fun α => g ω (σ, α)
  dsimp only
  rw [integral_pi_count_tilted]
  have hfrac : ∀ x : (Fin N → ℤˣ) × L,
      Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u
        (restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2) x +
          ∑ j ∈ Finset.range n,
            f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j)) /
      ∑ y : (Fin N → ℤˣ) × L, Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u
        (restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2) y +
          ∑ j ∈ Finset.range n,
            f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((y.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j)) =
      g ω (x.1, x.2.1) / ∑ y ∈ Finset.univ ×ˢ L, g ω y := fun x => by
    rw [htilted_eq x, hZ_eq, div_div_div_cancel_right₀ hS.ne']
  simp_rw [hfrac]
  rw [tsum_eq_sum (s := Fintype.piFinset fun _ : J => Finset.univ ×ˢ L)]
  · refine Finset.sum_bij (fun τ _ => fun j => ((τ j).1, (τ j).2.1))
      (fun τ _ => Fintype.mem_piFinset.2 fun j =>
        Finset.mem_product.2 ⟨Finset.mem_univ _, (τ j).2.2⟩)
      (fun τ₁ _ τ₂ _ h => funext fun j => by
        have hj := congrFun h j
        simp only [Prod.mk.injEq] at hj
        exact Prod.ext hj.1 (Subtype.ext hj.2))
      (fun τ hτ => ⟨fun j => ((τ j).1, ⟨(τ j).2,
        (Finset.mem_product.1 (Fintype.mem_piFinset.1 hτ j)).2⟩), Finset.mem_univ _, rfl⟩)
      (fun τ _ => by
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [(τ j).2.2])
  · intro τ hτ
    rw [Fintype.mem_piFinset] at hτ
    push Not at hτ
    obtain ⟨j, hj⟩ := hτ
    have h0 : (if τ j ∈ Finset.univ ×ˢ L then g ω (τ j) / ∑ x ∈ Finset.univ ×ˢ L, g ω x else 0) =
        0 := by simp [hj]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul]

/-- **Convergence of expected Gibbs averages of any bounded observable `Φ` of `J` replicas**
for fixed cascade weights `u_c` and fixed pattern count `n`, as `L → atTop` in `Finset (Fin r → ℕ)`.
-/
theorem tendsto_integral_gibbs_replica_truncatedCascadeWeight
    {J : Type*} [Fintype J]
    (hN : N ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (n : ℕ)
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u_c; α)) 1)
    {Φ : (J → (Fin N → ℤˣ) × (Fin r → ℕ)) → ℝ} {M : ℝ} (hΦ : ∀ τ, |Φ τ| ≤ M) :
    let PF := fullFieldLaw[r, N]
    let PJ := fullPerturbLaw[r, N]
    let PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
    let P := (PF.prod PJ).prod PX
    let g : ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → Fin N → ℝ)) →
        (Fin N → ℤˣ) × (Fin r → ℕ) → ℝ :=
      fun ω x => cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f h b u n ω x)
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ ω, ∫ τ : J → (Fin N → ℤˣ) × L, Φ (fun j => ((τ j).1, (τ j).2.1))
          ∂(Measure.pi fun _ : J => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
            enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω.1 x +
              ∑ j ∈ Finset.range n,
                f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j))
          ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX))
      atTop (𝓝 (∫ ω, ∑' τ : J → (Fin N → ℤˣ) × (Fin r → ℕ),
          (∏ j : J, g ω (τ j) / ∑' x, g ω x) * Φ τ ∂P)) := by
  classical
  intro PF PJ PX P g
  have hG : ∀ x, HasGaussianLaw (fun ω => fullRandomField h b u ω x) (PF.prod PJ) := fun x =>
    (hasGaussianLaw_fullRandomField hN h0 hm hb hb0 hu x).1
  have hsumm_g : ∀ᵐ ω ∂P, Summable (g ω) := by
    set V := N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2
    let shift : ℝ := -Real.log (2 ^ N) - N * h (Fin.last r) / 2
    have hexp := fun x =>
      integrable_and_integral_exp_fullLeafEnergy_le hN hf hC h0 hm hb hb0 hu n x
    have hint_g : ∀ x, Integrable (fun ω => g ω x) P := fun x => (hexp x).1.const_mul _
    have hsumm_int : Summable fun x : (Fin N → ℤˣ) × (Fin r → ℕ) => ∫ ω, g ω x ∂P := by
      have hprod_s : Summable fun x : (Fin N → ℤˣ) × (Fin r → ℕ) =>
          cascadeWeight(r, u_c; x.2) * (Real.exp (shift + n * (C : ℝ)) *
            Real.exp (√V + V / 2)) :=
        (summable_prod_of_nonneg (fun _ => by positivity)).2
          ⟨fun _ => hsum.summable.mul_right _, (hasSum_fintype _).summable⟩
      refine .of_nonneg_of_le (fun x => integral_nonneg fun ω =>
          mul_nonneg (hpos x.2).le (Real.exp_pos _).le) (fun x => ?_) hprod_s
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hexp x).2 (hpos x.2).le
    exact (ae_summable_and_integrable_tsum_of_ae_nonneg
      (f := fun (x : (Fin N → ℤˣ) × (Fin r → ℕ)) ω => g ω x)
      (fun x => ae_of_all _ fun ω => mul_nonneg (hpos x.2).le (Real.exp_pos _).le)
      hint_g hsumm_int).1
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∑' τ : J → (Fin N → ℤˣ) × (Fin r → ℕ),
          (∏ j : J, if τ j ∈ (Finset.univ ×ˢ L) then
              g ω (τ j) / ∑ x ∈ (Finset.univ ×ˢ L), g ω x else 0) * Φ τ)
      atTop (𝓝 (∑' τ : J → (Fin N → ℤˣ) × (Fin r → ℕ),
          (∏ j : J, g ω (τ j) / ∑' x, g ω x) * Φ τ)) := by
    filter_upwards [hsumm_g] with ω hω
    let a₀ : (Fin N → ℤˣ) × (Fin r → ℕ) := (fun _ => 1, fun _ => 0)
    have hgpos : ∀ x, 0 < g ω x := fun x => mul_pos (hpos x.2) (Real.exp_pos _)
    have hΨ : Summable fun τ : J → (Fin N → ℤˣ) × (Fin r → ℕ) =>
        (∏ j : J, g ω (τ j) / g ω a₀) * |Φ τ| := by
      have h1 : Summable fun τ : J → (Fin N → ℤˣ) × (Fin r → ℕ) =>
          (∏ j : J, g ω (τ j) / g ω a₀) * M :=
        (summable_prod_pi (fun _ : J => hω.div_const (g ω a₀))).mul_right M
      exact .of_nonneg_of_le (fun τ => mul_nonneg (Finset.prod_nonneg fun j _ =>
          div_nonneg (hgpos _).le (hgpos a₀).le) (abs_nonneg _))
        (fun τ => mul_le_mul_of_nonneg_left (hΦ τ) (Finset.prod_nonneg fun j _ =>
          div_nonneg (hgpos _).le (hgpos a₀).le)) h1
    have hconv := tendsto_truncated_replica_average (J := J) hgpos hω (a₀ := a₀) hΨ
    have hmap : Tendsto (fun L : Finset (Fin r → ℕ) => (Finset.univ : Finset (Fin N → ℤˣ)) ×ˢ L)
        atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro A
      refine ⟨A.image Prod.snd, fun L hL x hx => ?_⟩
      exact Finset.mem_product.2 ⟨Finset.mem_univ _, hL (Finset.mem_image_of_mem _ hx)⟩
    exact hconv.comp hmap
  have hbound : ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ᵐ ω ∂P,
      ‖∑' τ : J → (Fin N → ℤˣ) × (Fin r → ℕ),
          (∏ j : J, if τ j ∈ (Finset.univ ×ˢ L) then
              g ω (τ j) / ∑ x ∈ (Finset.univ ×ˢ L), g ω x else 0) * Φ τ‖ ≤ M := by
    filter_upwards [eventually_ge_atTop ({(fun _ : Fin r => (0 : ℕ))} : Finset (Fin r → ℕ))]
      with L hL
    have hLne : L.Nonempty := ⟨fun _ => 0, Finset.singleton_subset_iff.1 hL⟩
    refine ae_of_all _ fun ω => ?_
    have hA : ((Finset.univ : Finset (Fin N → ℤˣ)) ×ˢ L).Nonempty :=
      Finset.univ_nonempty.product hLne
    have hZpos : 0 < ∑ x ∈ Finset.univ ×ˢ L, g ω x :=
      Finset.sum_pos (fun x _ => mul_pos (hpos x.2) (Real.exp_pos _)) hA
    rw [Real.norm_eq_abs, tsum_eq_sum (s := Fintype.piFinset fun _ : J => Finset.univ ×ˢ L)]
    · calc |∑ τ ∈ Fintype.piFinset fun _ : J => Finset.univ ×ˢ L,
              (∏ j : J, if τ j ∈ Finset.univ ×ˢ L then
                  g ω (τ j) / ∑ x ∈ Finset.univ ×ˢ L, g ω x else 0) * Φ τ|
          ≤ ∑ τ ∈ Fintype.piFinset fun _ : J => Finset.univ ×ˢ L,
              |(∏ j : J, if τ j ∈ Finset.univ ×ˢ L then
                  g ω (τ j) / ∑ x ∈ Finset.univ ×ˢ L, g ω x else 0) * Φ τ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ τ ∈ Fintype.piFinset fun _ : J => Finset.univ ×ˢ L,
              (∏ j : J, g ω (τ j) / ∑ x ∈ Finset.univ ×ˢ L, g ω x) * M := by
            refine Finset.sum_le_sum fun τ hτ => ?_
            have hmem : ∀ j, τ j ∈ Finset.univ ×ˢ L := Fintype.mem_piFinset.1 hτ
            simp only [hmem, ↓reduceIte, abs_mul]
            rw [abs_of_nonneg (Finset.prod_nonneg fun j _ =>
              div_nonneg (mul_nonneg (hpos _).le (Real.exp_pos _).le) hZpos.le)]
            exact mul_le_mul_of_nonneg_left (hΦ τ) (Finset.prod_nonneg fun j _ =>
              div_nonneg (mul_nonneg (hpos _).le (Real.exp_pos _).le) hZpos.le)
        _ = (∑ τ ∈ Fintype.piFinset fun _ : J => Finset.univ ×ˢ L,
              ∏ j : J, g ω (τ j) / ∑ x ∈ Finset.univ ×ˢ L, g ω x) * M := by
            rw [← Finset.sum_mul]
        _ = (∏ _j : J, ∑ x ∈ Finset.univ ×ˢ L, g ω x / ∑ y ∈ Finset.univ ×ˢ L, g ω y) * M := by
            rw [Finset.prod_univ_sum]
        _ = M := by
            simp_rw [← Finset.sum_div, div_self hZpos.ne', Finset.prod_const_one, one_mul]
    · intro τ hτ
      rw [Fintype.mem_piFinset] at hτ
      push Not at hτ
      obtain ⟨j, hj⟩ := hτ
      have h0 : (if τ j ∈ Finset.univ ×ˢ L then g ω (τ j) / ∑ x ∈ Finset.univ ×ˢ L, g ω x else 0) =
          0 := by simp [hj]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul]
  have hmeas_L : ∀ L : Finset (Fin r → ℕ),
      AEStronglyMeasurable (fun ω => ∑' τ : J → (Fin N → ℤˣ) × (Fin r → ℕ),
          (∏ j : J, if τ j ∈ (Finset.univ ×ˢ L) then
              g ω (τ j) / ∑ x ∈ (Finset.univ ×ˢ L), g ω x else 0) * Φ τ) P := fun L => by
    have hgm : ∀ x, AEMeasurable (fun ω => g ω x) P := fun x => by
      have hm1 : AEMeasurable (fun ω : (FullFieldDisorder r N × FullPerturbDisorder r N) ×
          (ℕ → Fin N → ℝ) => fullRandomField h b u ω.1 x) P :=
        (hG x).aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hm2 : Measurable fun ω : (FullFieldDisorder r N × FullPerturbDisorder r N) ×
          (ℕ → Fin N → ℝ) => ∑ j ∈ Finset.range n,
            f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j) :=
        Finset.measurable_sum _ fun j _ => hf.comp
          ((continuous_const.dotProduct continuous_id).measurable.comp
            ((measurable_pi_apply j).comp measurable_snd))
      exact aemeasurable_const.mul (Real.measurable_exp.comp_aemeasurable
        ((aemeasurable_const.add hm1).add hm2.aemeasurable))
    have hrew : (fun ω => ∑' τ : J → (Fin N → ℤˣ) × (Fin r → ℕ),
          (∏ j : J, if τ j ∈ (Finset.univ ×ˢ L) then
              g ω (τ j) / ∑ x ∈ (Finset.univ ×ˢ L), g ω x else 0) * Φ τ) =
        fun ω => ∑ τ ∈ Fintype.piFinset (fun _ : J => Finset.univ ×ˢ L),
          (∏ j : J, g ω (τ j) / ∑ x ∈ (Finset.univ ×ˢ L), g ω x) * Φ τ := by
      funext ω
      rw [tsum_eq_sum (s := Fintype.piFinset fun _ : J => Finset.univ ×ˢ L)]
      · refine Finset.sum_congr rfl fun τ hτ => ?_
        congr 1
        refine Finset.prod_congr rfl fun j _ => by simp [Fintype.mem_piFinset.1 hτ j]
      · intro τ hτ
        rw [Fintype.mem_piFinset] at hτ
        push Not at hτ
        obtain ⟨j, hj⟩ := hτ
        have h0 : (if τ j ∈ Finset.univ ×ˢ L then
            g ω (τ j) / ∑ x ∈ Finset.univ ×ˢ L, g ω x else 0) = 0 := by simp [hj]
        rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul]
    rw [hrew]
    exact (Finset.aemeasurable_fun_sum _ fun τ _ =>
      (Finset.aemeasurable_fun_prod _ fun j _ =>
        (hgm (τ j)).div (Finset.aemeasurable_fun_sum _ fun x _ => hgm x)).mul
        aemeasurable_const).aestronglyMeasurable
  have hconv_int := tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Eventually.of_forall hmeas_L) hbound (integrable_const M) hlim_ae
  refine hconv_int.congr' ?_
  filter_upwards [eventually_ge_atTop ({(fun _ : Fin r => (0 : ℕ))} : Finset (Fin r → ℕ))]
    with L hL
  exact (integral_gibbs_replica_eq_full_truncated hf h b u n hpos Φ
    ⟨fun _ => 0, Finset.singleton_subset_iff.1 hL⟩).symm

/-- **Convergence of cascade-averaged Poisson-mean Gibbs replica averages** as `L → atTop` in
`Finset (Fin r → ℕ)`. This covers simultaneously:
- the `h`-derivative (`J = Fin 2`, `Φ(τ) = (σ⁰ · σ¹) λ(γ⁰ ∧ γ¹)`),
- the tree-overlap law (`J = Fin 2`, `Φ(τ) = 1{γ⁰ ∧ γ¹ ≥ k}`),
- any finite-replica observable in the joint overlap array `(R, T)`. -/
theorem tendsto_cascade_integral_gibbs_replica
    {J : Type*} [Fintype J]
    (hN : N ≠ 0) {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (t : ℝ)
    {Φ : (J → (Fin N → ℤˣ) × (Fin r → ℕ)) → ℝ} {M : ℝ} (hΦ : ∀ τ, |Φ τ| ≤ M) :
    let PF := fullFieldLaw[r, N]
    let PJ := fullPerturbLaw[r, N]
    let PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
    let P := (PF.prod PJ).prod PX
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ u_c, ∫ n : ℕ, ∫ ω, ∫ τ : J → (Fin N → ℤˣ) × L, Φ (fun j => ((τ j).1, (τ j).2.1))
          ∂(Measure.pi fun _ : J => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
            enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω.1 x +
              ∑ j ∈ Finset.range n,
                f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j))
          ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)
          ∂poissonMeasure (N * t).toNNReal ∂cascadeLaw(ζ))
      atTop (𝓝 (∫ u_c, ∫ n : ℕ, ∫ ω, ∑' τ : J → (Fin N → ℤˣ) × (Fin r → ℕ),
          (∏ j : J, (cascadeWeight(r, u_c; (τ j).2) * Real.exp (fullLeafEnergy f h b u n ω (τ j))) /
            ∑' x, cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f h b u n ω x)) * Φ τ
        ∂P ∂poissonMeasure (N * t).toNNReal ∂cascadeLaw(ζ))) := by
  classical
  intro PF PJ PX P
  have hlim_uc : ∀ᵐ u_c ∂cascadeLaw(ζ),
      Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ n : ℕ, ∫ ω, ∫ τ : J → (Fin N → ℤˣ) × L, Φ (fun j => ((τ j).1, (τ j).2.1))
          ∂(Measure.pi fun _ : J => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
            enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω.1 x +
              ∑ j ∈ Finset.range n,
                f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j))
          ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)
          ∂poissonMeasure (N * t).toNNReal)
      atTop (𝓝 (∫ n : ℕ, ∫ ω, ∑' τ : J → (Fin N → ℤˣ) × (Fin r → ℕ),
          (∏ j : J, (cascadeWeight(r, u_c; (τ j).2) * Real.exp (fullLeafEnergy f h b u n ω (τ j))) /
            ∑' x, cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f h b u n ω x)) * Φ τ
        ∂P ∂poissonMeasure (N * t).toNNReal)) := by
    filter_upwards [ae_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono (HasLaw.id (μ := cascadeLaw(ζ)))]
      with u_c ⟨hpos, hsum⟩
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (Eventually.of_forall fun _ => .of_discrete) ?_ (integrable_const M)
      (ae_of_all _ fun n =>
        tendsto_integral_gibbs_replica_truncatedCascadeWeight hN hf hC h0 hm hb hb0 hu n
          hpos hsum hΦ)
    filter_upwards [eventually_ge_atTop ({(fun _ : Fin r => (0 : ℕ))} : Finset (Fin r → ℕ))]
      with L hL
    have : Nonempty L := ⟨⟨fun _ => 0, Finset.singleton_subset_iff.1 hL⟩⟩
    refine ae_of_all _ fun n => ?_
    have hle := norm_integral_le_of_norm_le_const
      (μ := ((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)
      (f := fun ω => ∫ τ : J → (Fin N → ℤˣ) × L, Φ (fun j => ((τ j).1, (τ j).2.1))
        ∂(Measure.pi fun _ : J => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
          enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω.1 x +
            ∑ j ∈ Finset.range n,
              f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j)))
      (C := M) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact abs_integral_pi_count_tilted_le _ fun τ => hΦ _)
    simpa [probReal_univ] using hle
  have hmeas_uc : ∀ L : Finset (Fin r → ℕ),
      AEStronglyMeasurable (fun u_c =>
        ∫ n : ℕ, ∫ ω, ∫ τ : J → (Fin N → ℤˣ) × L, Φ (fun j => ((τ j).1, (τ j).2.1))
          ∂(Measure.pi fun _ : J => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
            enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω.1 x +
              ∑ j ∈ Finset.range n,
                f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j))
          ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)
          ∂poissonMeasure (N * t).toNNReal) cascadeLaw(ζ) := fun L => by
    have hinner_m : ∀ n : ℕ, Measurable fun p : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
        ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ)) =>
        ∫ τ : J → (Fin N → ℤˣ) × L, Φ (fun j => ((τ j).1, (τ j).2.1))
          ∂(Measure.pi fun _ : J => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
            enrichedBaseEnergy (truncatedCascadeWeight L p.1) h b u p.2.1 x +
              ∑ j ∈ Finset.range n,
                f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ p.2.2 j)) := fun n => by
      have hrew : ∀ p : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
          ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ)),
          (∫ τ : J → (Fin N → ℤˣ) × L, Φ (fun j => ((τ j).1, (τ j).2.1))
            ∂(Measure.pi fun _ : J => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
              enrichedBaseEnergy (truncatedCascadeWeight L p.1) h b u p.2.1 x +
                ∑ j ∈ Finset.range n,
                  f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ p.2.2 j))) =
          ∑ τ : J → (Fin N → ℤˣ) × L,
            (∏ j : J, Real.exp
                (enrichedBaseEnergy (truncatedCascadeWeight L p.1) h b u p.2.1 (τ j) +
                  ∑ k ∈ Finset.range n,
                    f ((fun i : Fin N => (√(N : ℝ))⁻¹ * (((τ j).1 i : ℤ) : ℝ)) ⬝ᵥ p.2.2 k)) /
              ∑ x : (Fin N → ℤˣ) × L,
                Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L p.1) h b u p.2.1 x +
                  ∑ k ∈ Finset.range n,
                    f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ p.2.2 k))) *
              Φ (fun j => ((τ j).1, (τ j).2.1)) := fun p => integral_pi_count_tilted _ _
      simp_rw [hrew]
      have hE_m : ∀ x : (Fin N → ℤˣ) × L,
          Measurable fun p : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
            ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ)) =>
            enrichedBaseEnergy (truncatedCascadeWeight L p.1) h b u p.2.1 x +
              ∑ k ∈ Finset.range n,
                f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ p.2.2 k) := fun x => by
        unfold enrichedBaseEnergy
        refine ((((measurable_const.add (Real.measurable_log.comp
            ((measurable_truncatedCascadeWeight L x.2).comp measurable_fst))).sub
            measurable_const).add ?_).add ?_).add ?_
        · simp only [dotProduct]
          exact (Finset.measurable_sum _ fun k _ =>
            measurable_const.mul (measurable_pi_apply k)).comp
              (measurable_fst.comp (measurable_fst.comp measurable_snd))
        · exact (measurable_tsum_dotProduct _).comp
            (measurable_snd.comp (measurable_fst.comp measurable_snd))
        · exact Finset.measurable_sum _ fun k _ =>
            hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
              ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)))
      exact Finset.measurable_sum _ fun τ _ =>
        (Finset.measurable_prod _ fun j _ =>
          (Real.measurable_exp.comp (hE_m (τ j))).div
            (Finset.measurable_sum _ fun x _ => Real.measurable_exp.comp (hE_m x))).mul
          measurable_const
    have : IsProbabilityMeasure (fieldLaw[N, L]) := inferInstance
    have : IsProbabilityMeasure (perturbLaw[N, L]) := inferInstance
    have : IsProbabilityMeasure PX := inferInstance
    have hprod : Measurable fun p : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ℕ =>
        ∫ ω, ∫ τ : J → (Fin N → ℤˣ) × L, Φ (fun j => ((τ j).1, (τ j).2.1))
          ∂(Measure.pi fun _ : J => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
            enrichedBaseEnergy (truncatedCascadeWeight L p.1) h b u ω.1 x +
              ∑ j ∈ Finset.range p.2,
                f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j))
          ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) :=
      measurable_from_prod_countable_left fun n =>
        (hinner_m n).stronglyMeasurable.integral_prod_right.measurable
    exact (hprod.stronglyMeasurable.integral_prod_right
      (ν := poissonMeasure (N * t).toNNReal)).aestronglyMeasurable
  have hbound_uc : ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ᵐ u_c ∂cascadeLaw(ζ),
      ‖∫ n : ℕ, ∫ ω, ∫ τ : J → (Fin N → ℤˣ) × L, Φ (fun j => ((τ j).1, (τ j).2.1))
          ∂(Measure.pi fun _ : J => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
            enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω.1 x +
              ∑ j ∈ Finset.range n,
                f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j))
          ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)
          ∂poissonMeasure (N * t).toNNReal‖ ≤ M := by
    filter_upwards [eventually_ge_atTop ({(fun _ : Fin r => (0 : ℕ))} : Finset (Fin r → ℕ))]
      with L hL
    have : Nonempty L := ⟨⟨fun _ => 0, Finset.singleton_subset_iff.1 hL⟩⟩
    refine ae_of_all _ fun u_c => ?_
    have hle := norm_integral_le_of_norm_le_const (μ := poissonMeasure (N * t).toNNReal)
      (f := fun n => ∫ ω, ∫ τ : J → (Fin N → ℤˣ) × L, Φ (fun j => ((τ j).1, (τ j).2.1))
        ∂(Measure.pi fun _ : J => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
          enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω.1 x +
            ∑ j ∈ Finset.range n,
              f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j))
        ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)) (C := M)
      (ae_of_all _ fun n => by
        have h1 := norm_integral_le_of_norm_le_const
          (μ := ((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)
          (f := fun ω => ∫ τ : J → (Fin N → ℤˣ) × L, Φ (fun j => ((τ j).1, (τ j).2.1))
            ∂(Measure.pi fun _ : J => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
              enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω.1 x +
                ∑ j ∈ Finset.range n,
                  f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j)))
          (C := M) (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs]
            exact abs_integral_pi_count_tilted_le _ fun τ => hΦ _)
        simpa [probReal_univ] using h1)
    simpa [probReal_univ] using hle
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Eventually.of_forall hmeas_uc) hbound_uc (integrable_const M) hlim_uc

/-- **Helper: `L¹` convergence of `enrichedLogPartition` at fixed `u_c` and `n`**
when pulled back to the full-tree disorder space. -/
private theorem tendsto_integral_abs_enrichedLogPartition_sub_full_n
    (hN : N ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u_c; α)) 1) (n : ℕ) :
    let PF := fullFieldLaw[r, N]
    let PJ := fullPerturbLaw[r, N]
    let PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
    let P := (PF.prod PJ).prod PX
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ ω, |enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n
            ((restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2), ω.2) -
          Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
            ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)))| ∂P)
      atTop (𝓝 0) := by
  intro PF PJ PX P
  set V := N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2
  let shift : ℝ := -Real.log (2 ^ N) - N * h (Fin.last r) / 2
  have hG : ∀ x, HasGaussianLaw (fun ω => fullRandomField h b u ω x) (PF.prod PJ) := fun x =>
    (hasGaussianLaw_fullRandomField hN h0 hm hb hb0 hu x).1
  have hexp := fun α σ =>
    integrable_and_integral_exp_fullLeafEnergy_le hN hf hC h0 hm hb hb0 hu n (σ, α)
  have hint_f : ∀ α : Fin r → ℕ, Integrable (fun ω => cascadeWeight(r, u_c; α) *
      ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) P := fun α =>
    (integrable_finsetSum _ fun σ _ => (hexp α σ).1).const_mul _
  have hsumm : Summable fun α : Fin r → ℕ => ∫ ω, cascadeWeight(r, u_c; α) *
      ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)) ∂P := by
    let B : ℝ := ∑ _σ : Fin N → ℤˣ,
      Real.exp (shift + n * (C : ℝ)) * Real.exp (√V + V / 2)
    refine .of_nonneg_of_le
      (fun α => integral_nonneg fun ω => mul_nonneg (hpos α).le
        (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))
      (fun α => ?_) (hsum.summable.mul_right B)
    rw [integral_const_mul, integral_finsetSum _ fun σ _ => (hexp α σ).1]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun σ _ => (hexp α σ).2) (hpos α).le
  have hlog0 : Integrable (fun ω => Real.log (cascadeWeight(r, u_c; fun _ => 0) *
      ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, fun _ => 0)))) P := by
    have hposS : ∀ ω, 0 < ∑ σ : Fin N → ℤˣ,
        Real.exp (fullLeafEnergy f h b u n ω (σ, fun _ => 0)) := fun ω =>
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    simp_rw [Real.log_mul (hpos _).ne' (hposS _).ne']
    refine (integrable_const _).add (integrable_log_sum_exp fun σ => ?_)
    have h1 : Integrable (fun ω : (FullFieldDisorder r N × FullPerturbDisorder r N) ×
        (ℕ → Fin N → ℝ) => fullRandomField h b u ω.1 (σ, fun _ => 0)) P :=
      (hG (σ, fun _ => 0)).integrable.comp_fst PX
    have h2 : Integrable (fun ω : (FullFieldDisorder r N × FullPerturbDisorder r N) ×
        (ℕ → Fin N → ℝ) => ∑ j ∈ Finset.range n,
          f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ⬝ᵥ ω.2 j)) P :=
      Integrable.of_bound
        (Finset.measurable_sum _ fun j _ => hf.comp
          ((continuous_const.dotProduct continuous_id).measurable.comp
            ((measurable_pi_apply j).comp measurable_snd))).aestronglyMeasurable
        (n * (C : ℝ)) (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs]
          exact (Finset.abs_sum_le_sum_abs _ _).trans <|
            (Finset.sum_le_sum fun j _ => hC _).trans <| by simp)
    exact ((integrable_const shift).add h1).add h2
  have hL1 := tendsto_integral_abs_log_sum_sub_log_tsum (a₀ := fun _ : Fin r => 0)
    (fun α => ae_of_all _ fun ω => mul_nonneg (hpos α).le
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))
    hint_f hsumm
    (ae_of_all _ fun ω => mul_pos (hpos _)
      (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty))
    hlog0
  have hlogS : Tendsto
      (fun L : Finset (Fin r → ℕ) => |Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β))|)
      atTop (𝓝 0) := by
    simpa [Real.log_one] using (hsum.log one_ne_zero).abs
  have hsum0 : Tendsto (fun L : Finset (Fin r → ℕ) =>
      (∫ ω, |Real.log (∑ α ∈ L, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) -
        Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)))| ∂P) +
      |Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β))|) atTop (𝓝 0) := by
    simpa using hL1.add hlogS
  refine squeeze_zero' (Eventually.of_forall fun L => integral_nonneg fun _ => abs_nonneg _)
    ?_ hsum0
  filter_upwards [eventually_ge_atTop ({(fun _ : Fin r => (0 : ℕ))} : Finset (Fin r → ℕ))]
    with L hL
  have hLne : L.Nonempty := ⟨fun _ => 0, Finset.singleton_subset_iff.1 hL⟩
  have : Nonempty L := Finset.nonempty_coe_sort.2 hLne
  have hS : 0 < ∑ β ∈ L, cascadeWeight(r, u_c; β) := Finset.sum_pos (fun β _ => hpos β) hLne
  have hpt : ∀ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n
      ((restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2), ω.2) =
      Real.log (∑ α ∈ L, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) -
      Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) := fun ω => by
    rw [enrichedLogPartition_restrict f (truncatedCascadeWeight_pos hpos)]
    have hrew : ∑ α : L, truncatedCascadeWeight L u_c α *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α.1)) =
        (∑ α ∈ L, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) /
        ∑ β ∈ L, cascadeWeight(r, u_c; β) := by
      rw [Finset.sum_div, ← Finset.sum_coe_sort L]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [truncatedCascadeWeight, hS, ↓reduceIte]; ring
    have hnum_pos : 0 < ∑ α ∈ L, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)) :=
      Finset.sum_pos (fun α _ => mul_pos (hpos α)
        (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)) hLne
    rw [hrew, Real.log_div hnum_pos.ne' hS.ne']
  have hint_full := (integrable_log_tsum_and_tendsto_integral_log_sum (a₀ := fun _ : Fin r => 0)
    (fun α => ae_of_all _ fun ω => mul_nonneg (hpos α).le
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))
    hint_f hsumm
    (ae_of_all _ fun ω => mul_pos (hpos _)
      (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty))
    hlog0).1
  have hmp : MeasurePreserving
      (fun ω : (FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → Fin N → ℝ) =>
        ((restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2), ω.2))
      P (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) :=
    ((measurePreserving_restrictFieldDisorder L).prod
      (measurePreserving_restrictPerturbDisorder L)).prod (MeasurePreserving.id PX)
  have hint_L : Integrable (fun ω => enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n
      ((restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2), ω.2)) P := by
    have hB0 : Integrable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) ×
        (ℕ → Fin N → ℝ) => Real.log (∑ x : (Fin N → ℤˣ) × L,
          Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω.1 x)))
        (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) := by
      have h1 := (variance_enrichedBaseEnergy_add_le hN (truncatedCascadeWeight L u_c) h0 hm
        hb hb0 hu 0).1.integrable one_le_two
      simpa only [Pi.zero_apply, add_zero] using h1.comp_fst PX
    have hi : Integrable
        (fun ω' => enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω')
        (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) :=
      integrable_log_sum_exp_add_sum_range
        (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)
        (fun x => ((measurable_enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u x).comp
          measurable_fst).aemeasurable)
        (fun j x => (hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
          ((measurable_pi_apply j).comp measurable_snd))).aemeasurable)
        (fun _ _ _ => hC _) hB0 n
    exact hmp.integrable_comp_of_integrable hi
  have hint_num : Integrable (fun ω => Real.log (∑ α ∈ L, cascadeWeight(r, u_c; α) *
      ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)))) P :=
    (hint_L.add (integrable_const (Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β))))).congr
      (ae_of_all _ fun ω => by simp only [Pi.add_apply]; rw [hpt ω]; ring)
  have hint_diff : Integrable (fun ω => |Real.log (∑ α ∈ L, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) -
      Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)))|) P :=
    (hint_num.sub hint_full).abs
  calc ∫ ω, |enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n
          ((restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2), ω.2) -
        Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)))| ∂P
      ≤ ∫ ω, (|Real.log (∑ α ∈ L, cascadeWeight(r, u_c; α) *
            ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) -
          Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
            ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)))| +
          |Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β))|) ∂P := by
        refine integral_mono (hint_L.sub hint_full).abs
          (hint_diff.add (integrable_const _)) fun ω => ?_
        rw [hpt ω]
        have hrew : Real.log (∑ α ∈ L, cascadeWeight(r, u_c; α) *
              ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) -
            Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) -
            Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
              ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) =
            (Real.log (∑ α ∈ L, cascadeWeight(r, u_c; α) *
              ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) -
            Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
              ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)))) -
            Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) := by ring
        rw [hrew]
        exact abs_sub _ _
    _ = (∫ ω, |Real.log (∑ α ∈ L, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) -
        Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)))| ∂P) +
        |Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β))| := by
        rw [integral_add hint_diff (integrable_const _),
          integral_const, probReal_univ, one_smul]

/-- **Helper: convergence of the expected `enrichedLogPartition` at fixed `u_c` and `n`.** -/
private theorem tendsto_integral_enrichedLogPartition_n
    (hN : N ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u_c; α)) 1) (n : ℕ) :
    let PF := fullFieldLaw[r, N]
    let PJ := fullPerturbLaw[r, N]
    let PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
    let P := (PF.prod PJ).prod PX
    Integrable (fun ω => Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)))) P ∧
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω
          ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX))
      atTop (𝓝 (∫ ω, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) ∂P)) := by
  intro PF PJ PX P
  set V := N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2
  let shift : ℝ := -Real.log (2 ^ N) - N * h (Fin.last r) / 2
  have hG : ∀ x, HasGaussianLaw (fun ω => fullRandomField h b u ω x) (PF.prod PJ) := fun x =>
    (hasGaussianLaw_fullRandomField hN h0 hm hb hb0 hu x).1
  have hexp := fun α σ =>
    integrable_and_integral_exp_fullLeafEnergy_le hN hf hC h0 hm hb hb0 hu n (σ, α)
  have hint_f : ∀ α : Fin r → ℕ, Integrable (fun ω => cascadeWeight(r, u_c; α) *
      ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) P := fun α =>
    (integrable_finsetSum _ fun σ _ => (hexp α σ).1).const_mul _
  have hsumm : Summable fun α : Fin r → ℕ => ∫ ω, cascadeWeight(r, u_c; α) *
      ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)) ∂P := by
    let B : ℝ := ∑ _σ : Fin N → ℤˣ, Real.exp (shift + n * (C : ℝ)) * Real.exp (√V + V / 2)
    refine .of_nonneg_of_le (fun α => integral_nonneg fun ω => mul_nonneg (hpos α).le
        (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))
      (fun α => ?_) (hsum.summable.mul_right B)
    rw [integral_const_mul, integral_finsetSum _ fun σ _ => (hexp α σ).1]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => (hexp α σ).2) (hpos α).le
  have hlog0 : Integrable (fun ω => Real.log (cascadeWeight(r, u_c; fun _ => 0) *
      ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, fun _ => 0)))) P := by
    have hposS : ∀ ω, 0 < ∑ σ : Fin N → ℤˣ,
        Real.exp (fullLeafEnergy f h b u n ω (σ, fun _ => 0)) := fun ω =>
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    simp_rw [Real.log_mul (hpos _).ne' (hposS _).ne']
    refine (integrable_const _).add (integrable_log_sum_exp fun σ => ?_)
    exact ((integrable_const shift).add ((hG (σ, fun _ => 0)).integrable.comp_fst PX)).add
      (Integrable.of_bound (Finset.measurable_sum _ fun j _ => hf.comp
        ((continuous_const.dotProduct continuous_id).measurable.comp
          ((measurable_pi_apply j).comp measurable_snd))).aestronglyMeasurable
        (n * (C : ℝ)) (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs]
          exact (Finset.abs_sum_le_sum_abs _ _).trans <|
            (Finset.sum_le_sum fun j _ => hC _).trans <| by simp))
  have hmain := integrable_log_tsum_and_tendsto_integral_log_sum (a₀ := fun _ : Fin r => 0)
    (fun α => ae_of_all _ fun ω => mul_nonneg (hpos α).le
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))
    hint_f hsumm
    (ae_of_all _ fun ω => mul_pos (hpos _)
      (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty))
    hlog0
  refine ⟨hmain.1, ?_⟩
  have hlogS : Tendsto
      (fun L : Finset (Fin r → ℕ) => Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)))
      atTop (𝓝 0) := by simpa [Real.log_one] using hsum.log one_ne_zero
  have hsub_lim := hmain.2.sub hlogS
  rw [sub_zero] at hsub_lim
  refine hsub_lim.congr' ?_
  filter_upwards [eventually_ge_atTop ({(fun _ : Fin r => (0 : ℕ))} : Finset (Fin r → ℕ))]
    with L hL
  exact (integral_enrichedLogPartition_eq_full_sub hN hf hC h0 hm hb hb0 hu hpos
    ⟨fun _ => 0, Finset.singleton_subset_iff.1 hL⟩ n).symm

/-- **Helper: convergence of the expected one-pattern increment at fixed `u_c` and `n`.** -/
private theorem tendsto_integral_enrichedLogPartition_succ_sub_n
    (hN : N ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u_c; α)) 1) (n : ℕ) :
    let PF := fullFieldLaw[r, N]
    let PJ := fullPerturbLaw[r, N]
    let PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
    let P := (PF.prod PJ).prod PX
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ ω, (enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u (n + 1) ω -
          enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω)
          ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX))
      atTop (𝓝 (∫ ω, (Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
            ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u (n + 1) ω (σ, α))) -
          Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
            ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)))) ∂P)) := by
  intro PF PJ PX P
  have h1 := tendsto_integral_enrichedLogPartition_n hN hf hC h0 hm hb hb0 hu hpos hsum (n + 1)
  have h2 := tendsto_integral_enrichedLogPartition_n hN hf hC h0 hm hb hb0 hu hpos hsum n
  rw [integral_sub h1.1 h2.1]
  refine (h1.2.sub h2.2).congr' ?_
  filter_upwards [eventually_ge_atTop ({(fun _ : Fin r => (0 : ℕ))} : Finset (Fin r → ℕ))]
    with L hL
  have : Nonempty L := ⟨⟨fun _ => 0, Finset.singleton_subset_iff.1 hL⟩⟩
  have hB0 : Integrable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → Fin N → ℝ) => Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω.1 x)))
      (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) := by
    have h1' := (variance_enrichedBaseEnergy_add_le hN (truncatedCascadeWeight L u_c) h0 hm
      hb hb0 hu 0).1.integrable one_le_two
    simpa only [Pi.zero_apply, add_zero] using h1'.comp_fst PX
  have hi : ∀ m, Integrable
      (fun ω' => enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u m ω')
      (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) := fun m =>
    integrable_log_sum_exp_add_sum_range
      (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)
      (fun x => ((measurable_enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u x).comp
        measurable_fst).aemeasurable)
      (fun j x => (hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
        ((measurable_pi_apply j).comp measurable_snd))).aemeasurable)
      (fun _ _ _ => hC _) hB0 m
  exact (integral_sub (hi (n + 1)) (hi n)).symm

/-- **Convergence of the `t`-derivative of `cascadeTruncatedMeanLogPartition`** as `L → atTop`
in `Finset (Fin r → ℕ)`: the expected one-pattern increment `𝔼[L_{N,L}(n + 1) - L_{N,L}(n)]`
converges to its full-cascade value. -/
theorem tendsto_cascade_time_derivative
    (hN : N ≠ 0) {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (t : ℝ) :
    let PF := fullFieldLaw[r, N]
    let PJ := fullPerturbLaw[r, N]
    let PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
    let P := (PF.prod PJ).prod PX
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ u_c, ∫ n : ℕ, ∫ ω,
          (enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u (n + 1) ω -
            enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω)
          ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)
          ∂poissonMeasure (N * t).toNNReal ∂cascadeLaw(ζ))
      atTop (𝓝 (∫ u_c, ∫ n : ℕ, ∫ ω,
          (Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
              ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u (n + 1) ω (σ, α))) -
            Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
              ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))))
        ∂P ∂poissonMeasure (N * t).toNNReal ∂cascadeLaw(ζ))) := by
  intro PF PJ PX P
  have hlim_uc : ∀ᵐ u_c ∂cascadeLaw(ζ),
      Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ n : ℕ, ∫ ω,
          (enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u (n + 1) ω -
            enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω)
          ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)
          ∂poissonMeasure (N * t).toNNReal)
      atTop (𝓝 (∫ n : ℕ, ∫ ω,
          (Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
              ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u (n + 1) ω (σ, α))) -
            Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
              ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))))
        ∂P ∂poissonMeasure (N * t).toNNReal)) := by
    filter_upwards [ae_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono (HasLaw.id (μ := cascadeLaw(ζ)))]
      with u_c ⟨hpos, hsum⟩
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (C : ℝ))
      (Eventually.of_forall fun _ => .of_discrete) ?_ (integrable_const (C : ℝ))
      (ae_of_all _ fun n =>
        tendsto_integral_enrichedLogPartition_succ_sub_n hN hf hC h0 hm hb hb0 hu hpos hsum n)
    filter_upwards [eventually_ge_atTop ({(fun _ : Fin r => (0 : ℕ))} : Finset (Fin r → ℕ))]
      with L hL
    have : Nonempty L := ⟨⟨fun _ => 0, Finset.singleton_subset_iff.1 hL⟩⟩
    refine ae_of_all _ fun n => ?_
    rw [Real.norm_eq_abs]
    have hB0 : Integrable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) ×
        (ℕ → Fin N → ℝ) => Real.log (∑ x : (Fin N → ℤˣ) × L,
          Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω.1 x)))
        (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) := by
      have h1 := (variance_enrichedBaseEnergy_add_le hN (truncatedCascadeWeight L u_c) h0 hm
        hb hb0 hu 0).1.integrable one_le_two
      simpa only [Pi.zero_apply, add_zero] using h1.comp_fst PX
    have hi : ∀ m, Integrable
        (fun ω' => enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u m ω')
        (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) := fun m =>
      integrable_log_sum_exp_add_sum_range
        (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)
        (fun x => ((measurable_enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u x).comp
          measurable_fst).aemeasurable)
        (fun j x => (hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
          ((measurable_pi_apply j).comp measurable_snd))).aemeasurable)
        (fun _ _ _ => hC _) hB0 m
    rw [integral_sub (hi (n + 1)) (hi n)]
    exact abs_integral_log_sum_exp_add_sum_range_succ_sub_le
      (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)
      (fun x => ((measurable_enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u x).comp
        measurable_fst).aemeasurable)
      (fun j x => (hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
        ((measurable_pi_apply j).comp measurable_snd))).aemeasurable)
      hB0 (fun _ _ _ => hC _) n
  have hmeas_uc : ∀ L : Finset (Fin r → ℕ),
      AEStronglyMeasurable (fun u_c =>
        ∫ n : ℕ, ∫ ω,
          (enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u (n + 1) ω -
            enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω)
          ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)
          ∂poissonMeasure (N * t).toNNReal) cascadeLaw(ζ) := fun L => by
    have hinner_m : ∀ n : ℕ, Measurable fun p : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
        ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ)) =>
        enrichedLogPartition f (truncatedCascadeWeight L p.1) h b u (n + 1) p.2 -
          enrichedLogPartition f (truncatedCascadeWeight L p.1) h b u n p.2 := fun n => by
      have hE_m : ∀ (m : ℕ) (x : (Fin N → ℤˣ) × L),
          Measurable fun p : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
            ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ)) =>
            enrichedBaseEnergy (truncatedCascadeWeight L p.1) h b u p.2.1 x +
              ∑ k ∈ Finset.range m,
                f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ p.2.2 k) :=
        fun m x => by
          unfold enrichedBaseEnergy
          refine ((((measurable_const.add (Real.measurable_log.comp
              ((measurable_truncatedCascadeWeight L x.2).comp measurable_fst))).sub
              measurable_const).add ?_).add ?_).add ?_
          · simp only [dotProduct]
            exact (Finset.measurable_sum _ fun k _ =>
              measurable_const.mul (measurable_pi_apply k)).comp
                (measurable_fst.comp (measurable_fst.comp measurable_snd))
          · exact (measurable_tsum_dotProduct _).comp
              (measurable_snd.comp (measurable_fst.comp measurable_snd))
          · exact Finset.measurable_sum _ fun k _ =>
              hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
                ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)))
      exact (Real.measurable_log.comp (Finset.measurable_sum _ fun x _ =>
        Real.measurable_exp.comp (hE_m (n + 1) x))).sub
        (Real.measurable_log.comp (Finset.measurable_sum _ fun x _ =>
          Real.measurable_exp.comp (hE_m n x)))
    have : IsProbabilityMeasure (fieldLaw[N, L]) := inferInstance
    have : IsProbabilityMeasure (perturbLaw[N, L]) := inferInstance
    have : IsProbabilityMeasure PX := inferInstance
    have hprod : Measurable fun p : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ℕ =>
        ∫ ω, (enrichedLogPartition f (truncatedCascadeWeight L p.1) h b u (p.2 + 1) ω -
          enrichedLogPartition f (truncatedCascadeWeight L p.1) h b u p.2 ω)
          ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) :=
      measurable_from_prod_countable_left fun n =>
        (hinner_m n).stronglyMeasurable.integral_prod_right.measurable
    exact (hprod.stronglyMeasurable.integral_prod_right
      (ν := poissonMeasure (N * t).toNNReal)).aestronglyMeasurable
  have hbound_uc : ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ᵐ u_c ∂cascadeLaw(ζ),
      ‖∫ n : ℕ, ∫ ω,
          (enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u (n + 1) ω -
            enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω)
          ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)
          ∂poissonMeasure (N * t).toNNReal‖ ≤ C := by
    filter_upwards [eventually_ge_atTop ({(fun _ : Fin r => (0 : ℕ))} : Finset (Fin r → ℕ))]
      with L hL
    have : Nonempty L := ⟨⟨fun _ => 0, Finset.singleton_subset_iff.1 hL⟩⟩
    refine ae_of_all _ fun u_c => ?_
    have hle := norm_integral_le_of_norm_le_const (μ := poissonMeasure (N * t).toNNReal)
      (f := fun n => ∫ ω, (enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u (n + 1) ω -
        enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω)
        ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)) (C := (C : ℝ))
      (ae_of_all _ fun n => by
        rw [Real.norm_eq_abs]
        have hB0 : Integrable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) ×
            (ℕ → Fin N → ℝ) => Real.log (∑ x : (Fin N → ℤˣ) × L,
              Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω.1 x)))
            (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) := by
          have h1 := (variance_enrichedBaseEnergy_add_le hN (truncatedCascadeWeight L u_c) h0 hm
            hb hb0 hu 0).1.integrable one_le_two
          simpa only [Pi.zero_apply, add_zero] using h1.comp_fst PX
        have hi : ∀ m, Integrable
            (fun ω' => enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u m ω')
            (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) := fun m =>
          integrable_log_sum_exp_add_sum_range
            (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)
            (fun x => ((measurable_enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u x).comp
              measurable_fst).aemeasurable)
            (fun j x => (hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
              ((measurable_pi_apply j).comp measurable_snd))).aemeasurable)
            (fun _ _ _ => hC _) hB0 m
        rw [integral_sub (hi (n + 1)) (hi n)]
        exact abs_integral_log_sum_exp_add_sum_range_succ_sub_le
          (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)
          (fun x => ((measurable_enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u x).comp
            measurable_fst).aemeasurable)
          (fun j x => (hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
            ((measurable_pi_apply j).comp measurable_snd))).aemeasurable)
          hB0 (fun _ _ _ => hC _) n)
    simpa [probReal_univ] using hle
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => (C : ℝ))
    (Eventually.of_forall hmeas_uc) hbound_uc (integrable_const (C : ℝ)) hlim_uc

/-- **Helper: `L¹` deviation convergence at fixed `u_c` and `n`.** -/
private theorem tendsto_integral_abs_enrichedLogPartition_sub_mean_n
    (hN : N ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (t : ℝ)
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u_c; α)) 1) (n : ℕ) :
    let PF := fullFieldLaw[r, N]
    let PJ := fullPerturbLaw[r, N]
    let PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
    let P := (PF.prod PJ).prod PX
    let rPo := (N * t).toNNReal
    let μ_full := ∫ m : ℕ, ∫ ω, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u m ω (σ, α))) ∂P ∂poissonMeasure rPo
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ ω, |enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω -
          enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h u|
        ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX))
      atTop (𝓝 (∫ ω, |Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) - μ_full| ∂P)) := by
  intro PF PJ PX P rPo μ_full
  have hmean_lim := tendsto_enrichedMeanLogPartition_truncatedCascadeWeight
    hN hf hC h0 hm hb hb0 hu t hpos hsum
  have hL1 := tendsto_integral_abs_enrichedLogPartition_sub_full_n
    hN hf hC h0 hm hb hb0 hu hpos hsum n
  have hint_full := (tendsto_integral_enrichedLogPartition_n
    hN hf hC h0 hm hb hb0 hu hpos hsum n).1
  have hmean_abs : Tendsto (fun L : Finset (Fin r → ℕ) =>
      |enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h u - μ_full|)
      atTop (𝓝 0) := by
    simpa only [μ_full, rPo, P, PF, PJ, PX, sub_self, abs_zero] using
      (hmean_lim.sub_const μ_full).abs
  have hsum0 : Tendsto (fun L : Finset (Fin r → ℕ) =>
      (∫ ω, |enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n
          ((restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2), ω.2) -
        Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)))| ∂P) +
      |enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h u - μ_full|)
      atTop (𝓝 0) := by simpa using hL1.add hmean_abs
  rw [Metric.tendsto_nhds] at hsum0 ⊢
  intro ε hε
  filter_upwards [hsum0 ε hε,
    eventually_ge_atTop ({(fun _ : Fin r => (0 : ℕ))} : Finset (Fin r → ℕ))] with L hLε hL0
  have : Nonempty L := ⟨⟨fun _ => 0, Finset.singleton_subset_iff.1 hL0⟩⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg
    (integral_nonneg fun _ => abs_nonneg _) (abs_nonneg _))] at hLε
  rw [Real.dist_eq]
  have hmp : MeasurePreserving
      (fun ω : (FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → Fin N → ℝ) =>
        ((restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2), ω.2))
      P (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) :=
    ((measurePreserving_restrictFieldDisorder L).prod
      (measurePreserving_restrictPerturbDisorder L)).prod (MeasurePreserving.id PX)
  have hB0 : Integrable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → Fin N → ℝ) => Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω.1 x)))
      (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) := by
    have h1 := (variance_enrichedBaseEnergy_add_le hN (truncatedCascadeWeight L u_c) h0 hm
      hb hb0 hu 0).1.integrable one_le_two
    simpa only [Pi.zero_apply, add_zero] using h1.comp_fst PX
  have hi : Integrable
      (fun ω' => enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω')
      (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) :=
    integrable_log_sum_exp_add_sum_range
      (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)
      (fun x => ((measurable_enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u x).comp
        measurable_fst).aemeasurable)
      (fun j x => (hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
        ((measurable_pi_apply j).comp measurable_snd))).aemeasurable)
      (fun _ _ _ => hC _) hB0 n
  set F_L : (FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → Fin N → ℝ) → ℝ :=
    fun ω => enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n
      ((restrictFieldDisorder L ω.1.1, restrictPerturbDisorder L ω.1.2), ω.2)
  set F_full : (FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → Fin N → ℝ) → ℝ :=
    fun ω => Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
      ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α)))
  set m_L : ℝ := enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h u
  have hi_pull : Integrable F_L P := hmp.integrable_comp_of_integrable hi
  have hpull : ∫ ω', |enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω' - m_L|
        ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) =
      ∫ ω, |F_L ω - m_L| ∂P := by
    have hsub_asm : AEStronglyMeasurable
        (fun ω' : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ) =>
          |enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω' - m_L|)
        (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) :=
      (hi.sub (integrable_const m_L)).abs.aestronglyMeasurable
    have hm_eq := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hsub_asm)
    rw [hmp.map_eq] at hm_eq
    exact hm_eq
  have htri : |∫ ω, |F_L ω - m_L| ∂P - ∫ ω, |F_full ω - μ_full| ∂P| ≤
      (∫ ω, |F_L ω - F_full ω| ∂P) + |m_L - μ_full| := by
    have hi1 : Integrable (fun ω => |F_L ω - m_L|) P := (hi_pull.sub (integrable_const _)).abs
    have hi2 : Integrable (fun ω => |F_full ω - μ_full|) P :=
      (hint_full.sub (integrable_const _)).abs
    have hi3 : Integrable (fun ω => |F_L ω - F_full ω|) P := (hi_pull.sub hint_full).abs
    rw [← integral_sub hi1 hi2]
    calc |∫ ω, (|F_L ω - m_L| - |F_full ω - μ_full|) ∂P|
        ≤ ∫ ω, |(|F_L ω - m_L| - |F_full ω - μ_full|)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (|F_L ω - F_full ω| + |m_L - μ_full|) ∂P := by
          refine integral_mono (hi1.sub hi2).abs (hi3.add (integrable_const _)) fun ω => ?_
          have h1 := abs_abs_sub_abs_le_abs_sub (F_L ω - m_L) (F_full ω - μ_full)
          have hrew : (F_L ω - m_L) - (F_full ω - μ_full) =
              (F_L ω - F_full ω) - (m_L - μ_full) := by ring
          rw [hrew] at h1
          exact h1.trans (abs_sub _ _)
      _ = (∫ ω, |F_L ω - F_full ω| ∂P) + |m_L - μ_full| := by
          rw [integral_add hi3 (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [hpull]
  exact htri.trans_lt hLε

/-- **Helper: uniform `L¹` bound for `enrichedLogPartition` at fixed `u_c`, `L`, `n`.** -/
private theorem integral_abs_enrichedLogPartition_sub_mean_le_n
    (hN : N ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (t : ℝ) {L : Finset (Fin r → ℕ)} [Nonempty L]
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α)) (n : ℕ) :
    let PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
    let Q := ((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX
    let rPo := (N * t).toNNReal
    let B_var : ℝ := √(N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2)
    let B_mean : ℝ := (C : ℝ) * (rPo : ℝ) +
      (3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2
    ∫ ω, |enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω -
        enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h u| ∂Q ≤
      (B_var + 2 * B_mean) + 3 * (C : ℝ) * n := by
  intro PX Q rPo B_var B_mean
  have hB0_mem : MemLp (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → Fin N → ℝ) => Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω.1 x))) 2 Q := by
    have h1 := (variance_enrichedBaseEnergy_add_le hN (truncatedCascadeWeight L u_c) h0 hm
      hb hb0 hu 0).1
    simpa only [Pi.zero_apply, add_zero] using h1.comp_fst PX
  have hmem_n : MemLp (fun ω =>
      enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω) 2 Q :=
    memLp_two_log_sum_exp_add_sum_range Q
      (fun x => ((measurable_enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u x).comp
        measurable_fst).aemeasurable)
      (fun j x => (hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
        ((measurable_pi_apply j).comp measurable_snd))).aemeasurable)
      (fun _ _ _ => hC _) hB0_mem n
  have hi_n := hmem_n.integrable one_le_two
  have h0b := abs_enrichedMeanLogPartition_le_of_prob (L := L) hN hf hC
    (truncatedCascadeWeight_pos hpos) (sum_truncatedCascadeWeight u_c) h0 hm hb hb0 hu le_rfl
  simp only [enrichedMeanLogPartition, mul_zero, Real.toNNReal_zero, poissonMeasure_zero,
    integral_dirac, zero_add] at h0b
  have h0b' : |∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω ∂Q| ≤
      (3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2 := h0b
  have hstep : ∀ k : ℕ,
      |∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u (k + 1) ω ∂Q -
        ∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u k ω ∂Q| ≤ C := fun k =>
    abs_integral_log_sum_exp_add_sum_range_succ_sub_le Q
      (fun x => ((measurable_enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u x).comp
        measurable_fst).aemeasurable)
      (fun j x => (hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
        ((measurable_pi_apply j).comp measurable_snd))).aemeasurable)
      (hB0_mem.integrable one_le_two) (fun _ _ _ => hC _) k
  have hdiff_n : ∀ m : ℕ, |∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u m ω ∂Q -
      ∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω ∂Q| ≤ (C : ℝ) * m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have htri := abs_sub_le
        (∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u (k + 1) ω ∂Q)
        (∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u k ω ∂Q)
        (∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω ∂Q)
      push_cast; linarith [htri, hstep k, ih]
  have hmean_n_le : |∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω ∂Q| ≤
      B_mean + (C : ℝ) * n := by
    have h1 := abs_sub_abs_le_abs_sub
      (∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω ∂Q)
      (∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω ∂Q)
    have hC0 : 0 ≤ (C : ℝ) * (rPo : ℝ) := by positivity
    simp only [B_mean]
    linarith [h0b', hdiff_n n, h1]
  have hmean_Po_le : |enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h u| ≤
      B_mean := by
    have hdom_Po : Integrable (fun m : ℕ =>
        ((3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2) + (C : ℝ) * m)
        (poissonMeasure rPo) :=
      (integrable_const _).add ((integrable_natCast_poissonMeasure _).const_mul (C : ℝ))
    have h1 : ∀ m : ℕ, |∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u m ω ∂Q| ≤
        ((3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2) + (C : ℝ) * m := fun m => by
      have ht := abs_sub_abs_le_abs_sub
        (∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u m ω ∂Q)
        (∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω ∂Q)
      linarith [h0b', hdiff_n m, ht]
    have h2 := norm_integral_le_of_norm_le hdom_Po (ae_of_all _ fun m => by
      rw [Real.norm_eq_abs]; exact h1 m)
    rw [Real.norm_eq_abs, integral_add (integrable_const _)
        ((integrable_natCast_poissonMeasure _).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_natCast_poissonMeasure] at h2
    change |∫ x : ℕ, ∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u x ω ∂Q
      ∂poissonMeasure rPo| ≤ B_mean
    simp only [B_mean]
    linarith
  have hdev_n : ∫ ω, |enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω -
      ∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω' ∂Q| ∂Q ≤
      B_var + 2 * ((C : ℝ) * n) := by
    have hL1_0 : ∫ ω, |enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω -
        ∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω' ∂Q| ∂Q ≤ B_var := by
      have hv0 := variance_enrichedBaseEnergy_add_le hN (truncatedCascadeWeight L u_c) h0 hm
        hb hb0 hu (0 : (Fin N → ℤˣ) × L → ℝ)
      have hmem_base : MemLp (fun ω' : FieldDisorder N L × JointPerturbDisorder N L =>
          Real.log (∑ x, Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω' x)))
          2 ((fieldLaw[N, L]).prod (perturbLaw[N, L])) := by
        simpa only [Pi.zero_apply, add_zero] using hv0.1
      have hL1_base : ∫ ω', |Real.log (∑ x,
            Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω' x)) -
          ∫ ω'', Real.log (∑ x,
            Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω'' x))
            ∂((fieldLaw[N, L]).prod (perturbLaw[N, L]))|
          ∂((fieldLaw[N, L]).prod (perturbLaw[N, L])) ≤ B_var := by
        refine (integral_abs_sub_integral_le_sqrt_variance hmem_base).trans (Real.sqrt_le_sqrt ?_)
        simpa only [Pi.zero_apply, add_zero] using hv0.2
      have hfst_eq : ∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω' ∂Q =
          ∫ ω', Real.log (∑ x,
            Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω' x))
            ∂((fieldLaw[N, L]).prod (perturbLaw[N, L])) := by
        have h1 := integral_fun_fst (μ := (fieldLaw[N, L]).prod (perturbLaw[N, L])) (ν := PX)
          (fun ω' => Real.log (∑ x,
            Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω' x)))
        simpa only [enrichedLogPartition, Finset.range_zero, Finset.sum_empty, add_zero,
          probReal_univ, one_smul] using h1
      have hfst_abs := integral_fun_fst (μ := (fieldLaw[N, L]).prod (perturbLaw[N, L])) (ν := PX)
        (fun ω' => |Real.log (∑ x,
          Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω' x)) -
        ∫ ω'', Real.log (∑ x,
          Real.exp (enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω'' x))
          ∂((fieldLaw[N, L]).prod (perturbLaw[N, L]))|)
      simp only [probReal_univ, one_smul] at hfst_abs
      rw [hfst_eq]
      simpa only [enrichedLogPartition, Finset.range_zero, Finset.sum_empty, add_zero] using
        hfst_abs.trans_le hL1_base
    have hpt_n : ∀ ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ),
        |enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω -
          enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω| ≤ n * (C : ℝ) := by
      intro ω
      have h1 := abs_log_sum_exp_add_sum_range_sub_zero_le
        (B := fun (ω' : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ))
          (x : (Fin N → ℤˣ) × L) =>
          enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u ω'.1 x)
        (ε := fun (j : ℕ)
          (ω' : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ))
          (x : (Fin N → ℤˣ) × L) =>
          f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω'.2 j))
        (C := (C : ℝ)) (fun _ _ _ => hC _) n ω
      simpa only [enrichedLogPartition, Finset.range_zero, Finset.sum_empty, add_zero] using h1
    have h0_int' : Integrable (fun ω =>
        enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω) Q :=
      (hB0_mem.integrable one_le_two).congr (ae_of_all _ fun ω => by simp [enrichedLogPartition])
    have hi_dev0 : Integrable (fun ω =>
        |enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω -
          ∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω' ∂Q|) Q :=
      (h0_int'.sub (integrable_const _)).abs
    calc ∫ ω, |enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω -
            ∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω' ∂Q| ∂Q
        ≤ ∫ ω, (|enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω -
            ∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω' ∂Q| +
            2 * ((C : ℝ) * n)) ∂Q := by
          refine integral_mono (hi_n.sub (integrable_const _)).abs
            (hi_dev0.add (integrable_const _)) fun ω => ?_
          have h1 := hpt_n ω
          have h2 := hdiff_n n
          have hrew : enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω -
              ∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω' ∂Q =
              (enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω -
                ∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω' ∂Q) +
              (enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω -
                enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω) -
              (∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω' ∂Q -
                ∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω' ∂Q) := by
            ring
          rw [hrew]
          have h3 := abs_sub
            ((enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω -
              ∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω' ∂Q) +
            (enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω -
              enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω))
            (∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω' ∂Q -
              ∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω' ∂Q)
          have h4 := abs_add_le
            (enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω -
              ∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω' ∂Q)
            (enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω -
              enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω)
          linarith
      _ = (∫ ω, |enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω -
            ∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u 0 ω' ∂Q| ∂Q) +
          2 * ((C : ℝ) * n) := by
          rw [integral_add hi_dev0 (integrable_const _), integral_const, probReal_univ, one_smul]
      _ ≤ B_var + 2 * ((C : ℝ) * n) := by linarith
  have hi_dev : Integrable (fun ω =>
      |enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω -
        ∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω' ∂Q|) Q :=
    (hi_n.sub (integrable_const _)).abs
  calc ∫ ω, |enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω -
          enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h u| ∂Q
      ≤ ∫ ω, (|enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω -
          ∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω' ∂Q| +
          |∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω' ∂Q -
            enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h u|) ∂Q := by
        refine integral_mono (hi_n.sub (integrable_const _)).abs
          (hi_dev.add (integrable_const _)) fun ω => abs_sub_le _ _ _
    _ = (∫ ω, |enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω -
          ∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω' ∂Q| ∂Q) +
        |∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω' ∂Q -
          enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h u| := by
        rw [integral_add hi_dev (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ (B_var + 2 * ((C : ℝ) * n)) + (B_mean + (C : ℝ) * n + B_mean) := by
        have htri := abs_sub
          (∫ ω', enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω' ∂Q)
          (enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h u)
        linarith [hdev_n, hmean_n_le, hmean_Po_le, htri]
    _ = (B_var + 2 * B_mean) + 3 * (C : ℝ) * n := by ring

/-- **Convergence of the `L¹` deviation of `enrichedLogPartition` at fixed `u_c` and `t`** as
`L → atTop` in `Finset (Fin r → ℕ)`:
`𝔼_{n, ω} |L_{N, L}(n, ω) - 𝔼_{n, ω} L_{N, L}| → 𝔼_{n, ω} |L_N(n, ω) - 𝔼_{n, ω} L_N|`. -/
theorem tendsto_integral_abs_enrichedLogPartition_sub_mean
    (hN : N ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (t : ℝ)
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u_c; α)) 1) :
    let PF := fullFieldLaw[r, N]
    let PJ := fullPerturbLaw[r, N]
    let PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
    let P := (PF.prod PJ).prod PX
    let rPo := (N * t).toNNReal
    let μ_full := ∫ n : ℕ, ∫ ω, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
        ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) ∂P ∂poissonMeasure rPo
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ n : ℕ, ∫ ω,
          |enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω -
            enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h u|
          ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX) ∂poissonMeasure rPo)
      atTop (𝓝 (∫ n : ℕ, ∫ ω,
          |Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
            ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f h b u n ω (σ, α))) - μ_full|
        ∂P ∂poissonMeasure rPo)) := by
  intro PF PJ PX P rPo μ_full
  set B_var : ℝ := √(N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2)
  set B_mean : ℝ := (C : ℝ) * (rPo : ℝ) +
    (3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2
  have hbound : ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ᵐ n ∂poissonMeasure rPo,
      ‖∫ ω, |enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω -
          enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h u|
        ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod PX)‖ ≤
      (B_var + 2 * B_mean) + 3 * (C : ℝ) * n := by
    filter_upwards [eventually_ge_atTop ({(fun _ : Fin r => (0 : ℕ))} : Finset (Fin r → ℕ))]
      with L hL
    have : Nonempty L := ⟨⟨fun _ => 0, Finset.singleton_subset_iff.1 hL⟩⟩
    refine ae_of_all _ fun n => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    exact integral_abs_enrichedLogPartition_sub_mean_le_n hN hf hC h0 hm hb hb0 hu t hpos n
  have hdom_int : Integrable (fun n : ℕ => (B_var + 2 * B_mean) + 3 * (C : ℝ) * n)
      (poissonMeasure rPo) :=
    (integrable_const _).add ((integrable_natCast_poissonMeasure _).const_mul (3 * (C : ℝ)))
  exact tendsto_integral_filter_of_dominated_convergence
    (fun n : ℕ => (B_var + 2 * B_mean) + 3 * (C : ℝ) * n)
    (Eventually.of_forall fun _ => .of_discrete) hbound hdom_int
    (ae_of_all _ fun n =>
      tendsto_integral_abs_enrichedLogPartition_sub_mean_n hN hf hC h0 hm hb hb0 hu t hpos hsum n)

end Convergence

end SpinGlasses
