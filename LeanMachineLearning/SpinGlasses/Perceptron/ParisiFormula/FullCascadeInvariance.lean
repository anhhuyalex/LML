/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Dynamics.Ergodic.MeasurePreserving
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TsumNonneg
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.IntegrationByPartsRandomWeights
import LeanMachineLearning.ForMathlib.Probability.InfinitePiZip
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.TwoLeafOverlap
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeTruncationReplicas
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FullTreeDisorder
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.FiberSquares
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.TripleProduct
import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.FiberSquares
import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProd
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadeTotalMass
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Full-cascade invariance for the enriched model (Eq. (5.5))

For the full-tree enriched model introduced in `FullTreeDisorder.lean`, the hierarchical
magnetic field `z(γ)` and the vertex-indexed joint-monomial perturbations `Y_p(σ, γ)` factor
into a root Gaussian mark `η₀ : VertexMark N` and an independent tree of non-root vertex marks
`η : (Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N` with law `labelLaw(fun _ => vertexMarkLaw[N])`.

Conditioning on the root data `(n, η₀, g)` (pattern count, root mark, and patterns), the leaf
spin partition function `Z_spin(α) = ∑_σ exp(fullLeafEnergy ... (σ, α))` depends only on the
path marks `leafLabel η α` along the branch to `α`. Applying the Parisi recursion invariance of
the Ruelle cascade (`TiltedCascadeOverlap.lean`) yields:

* `SpinGlasses.fullCascade_treeOverlap_ge_eq` (OpenAI 2026, Eq. (5.5)): for every `k ≤ r`,
  the expected full-cascade Gibbs probability that two independent leaves share at least `k`
  ancestors equals `1` if `k = 0` and `1 - ζ (k - 1)` if `k ≥ 1`, independently of `(t, h, u)`.

Lemma 5.2 of the paper (the variance of the full-cascade log-partition function, cascade
included) is in `FullCascadeVariance.lean`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.1, Eq. (5.5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

section VertexMarkDecomposition

variable {r N : ℕ}

/-- One vertex's Gaussian mark: a standard Gaussian vector in `ℝ^N` (for the hierarchical magnetic
field) together with a family of perturbation tensors indexed by `(p₁, p₂) : ℕ × ℕ` and
`a : Fin p₁ → Fin N`. -/
abbrev VertexMark (N : ℕ) : Type :=
  (Fin N → ℝ) × (∀ p : ℕ × ℕ, (Fin p.1 → Fin N) → ℝ)

/-- Standard Gaussian law on a single `VertexMark N`. -/
scoped notation "vertexMarkLaw[" N "]" =>
  (Measure.prod (Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (Measure.infinitePi fun p : ℕ × ℕ => Measure.pi fun _ : Fin p.1 → Fin N => gaussianReal 0 1))

/-- Reconstruct `(FullFieldDisorder r N × FullPerturbDisorder r N)` from the root mark
`η₀ : VertexMark N` and the tree of non-root vertex marks `η`. -/
def assembleFullDisorder (r N : ℕ)
    (p : VertexMark N × ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N)) :
    FullFieldDisorder r N × FullPerturbDisorder r N :=
  (fun k => match k with
      | none => p.1.1
      | some ⟨q, x⟩ => (p.2 ⟨q.val, Fin.init x⟩ (x (Fin.last q.val))).1,
   fun m ⟨a, k⟩ => match k with
      | none => p.1.2 m a
      | some ⟨q, x⟩ => (p.2 ⟨q.val, Fin.init x⟩ (x (Fin.last q.val))).2 m a)

/-- Unzipping a tree of vertex marks into the tree of field marks and the tree of perturbation
marks preserves the laws. -/
private theorem measurePreserving_unzipVertexMarks (r N : ℕ) : MeasurePreserving
    (fun g : FullTreeIndex r → VertexMark N => (fun k => (g k).1, fun k => (g k).2))
    (Measure.infinitePi fun _ : FullTreeIndex r => vertexMarkLaw[N])
    ((fullFieldLaw[r, N]).prod
      (Measure.infinitePi fun _ : FullTreeIndex r =>
        Measure.infinitePi fun p : ℕ × ℕ => Measure.pi fun _ : Fin p.1 → Fin N =>
          gaussianReal 0 1)) :=
  ⟨by fun_prop, Measure.infinitePi_prod_map_unzip _ _⟩

/-- Moving the tree vertex from the outer to the inner index of the perturbation disorder
preserves the law. -/
private theorem measurePreserving_swapPerturbIndex (r N : ℕ) : MeasurePreserving
    (fun g : FullTreeIndex r → ∀ p : ℕ × ℕ, (Fin p.1 → Fin N) → ℝ =>
      fun (p : ℕ × ℕ) (q : (Fin p.1 → Fin N) × FullTreeIndex r) => g q.2 p q.1)
    (Measure.infinitePi fun _ : FullTreeIndex r =>
      Measure.infinitePi fun p : ℕ × ℕ => Measure.pi fun _ : Fin p.1 → Fin N =>
        gaussianReal 0 1)
    (fullPerturbLaw[r, N]) := by
  have hrow : ∀ p : ℕ × ℕ, MeasurePreserving
      (fun (x : FullTreeIndex r → (Fin p.1 → Fin N) → ℝ)
        (q : (Fin p.1 → Fin N) × FullTreeIndex r) => x q.2 q.1)
      (Measure.infinitePi fun _ : FullTreeIndex r =>
        Measure.pi fun _ : Fin p.1 → Fin N => gaussianReal 0 1)
      (Measure.infinitePi fun _ : (Fin p.1 → Fin N) × FullTreeIndex r => gaussianReal 0 1) :=
    fun p => by
      simpa only [Measure.infinitePi_eq_pi] using
        Measure.measurePreserving_infinitePi_infinitePi_comp_of_injective
          (fun (_ : FullTreeIndex r) (_ : Fin p.1 → Fin N) => gaussianReal 0 1)
          (e := fun q : (Fin p.1 → Fin N) × FullTreeIndex r => ⟨q.2, q.1⟩)
          (by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl)
  exact (measurePreserving_piMap_infinitePi hrow).comp
    (Measure.measurePreserving_infinitePi_infinitePi_swap _)

/-- `assembleFullDisorder r N` pushes `vertexMarkLaw[N] ⊗ labelLaw(fun _ => vertexMarkLaw[N])`
to `fullFieldLaw[r, N] ⊗ fullPerturbLaw[r, N]`. -/
theorem measurePreserving_assembleFullDisorder (r N : ℕ) :
    MeasurePreserving (assembleFullDisorder r N)
      (vertexMarkLaw[N].prod labelLaw(fun _ => vertexMarkLaw[N]))
      fullDisorderLaw[r, N] := by
  have hcurry : MeasurePreserving
      (fun (f : (Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N) (v : Σ q : Fin r, Fin (q.val + 1) → ℕ) =>
        f ⟨v.1.val, Fin.init v.2⟩ (v.2 (Fin.last v.1.val)))
      labelLaw(fun _ => vertexMarkLaw[N])
      (Measure.infinitePi fun _ : Σ q : Fin r, Fin (q.val + 1) → ℕ => vertexMarkLaw[N]) := by
    refine Measure.measurePreserving_infinitePi_infinitePi_comp_of_injective
      (fun (_ : Σ l : ℕ, Fin l → ℕ) (_ : ℕ) => vertexMarkLaw[N])
      (e := fun v : Σ q : Fin r, Fin (q.val + 1) → ℕ =>
        ⟨⟨v.1.val, Fin.init v.2⟩, v.2 (Fin.last v.1.val)⟩) ?_
    rintro ⟨q₁, x₁⟩ ⟨q₂, x₂⟩ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    obtain ⟨⟨hq, hinit⟩, hlast⟩ := h
    obtain rfl : q₁ = q₂ := Fin.ext hq
    rw [← Fin.snoc_init_self x₁, ← Fin.snoc_init_self x₂, eq_of_heq hinit, hlast]
  have hcomp := ((MeasurePreserving.id _).prod (measurePreserving_swapPerturbIndex r N)).comp
    ((measurePreserving_unzipVertexMarks r N).comp
      ((Measure.measurePreserving_optionRec_prod_infinitePi
        fun _ : FullTreeIndex r => vertexMarkLaw[N]).comp ((MeasurePreserving.id _).prod hcurry)))
  convert hcomp using 1
  funext ⟨η₀, η⟩
  exact Prod.ext (funext fun k => by cases k <;> rfl)
    (funext fun m => funext fun ⟨a, k⟩ => by cases k <;> rfl)

/-- The random field at spin `σ` as a function of the root mark `η₀` and the `r` path marks
`θ : Fin r → VertexMark N` along a branch. -/
noncomputable def pathRandomField (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (η₀ : VertexMark N) (θ : Fin r → VertexMark N) (σ : Fin N → ℤˣ) : ℝ :=
  ((√(h 0) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ η₀.1 +
    ∑ q : Fin r, (√(h q.succ - h q.castSucc) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ (θ q).1) +
  ∑' p : ℕ × ℕ, (b p * u p) *
    (∑ a : Fin p.1 → Fin N,
      (∏ i : Fin p.1, (√(N : ℝ))⁻¹ * ((σ (a i) : ℤ) : ℝ)) *
        (√(((1 : ℝ) / (r + 1 : ℝ)) ^ p.2) * η₀.2 p a +
          ∑ q : Fin r,
            √((((q.val + 2 : ℕ) : ℝ) / (r + 1 : ℝ)) ^ p.2 -
              (((q.val + 1 : ℕ) : ℝ) / (r + 1 : ℝ)) ^ p.2) *
              (θ q).2 p a))

theorem fullRandomField_assembleFullDisorder (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (η₀ : VertexMark N) (η : (Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N)
    (σ : Fin N → ℤˣ) (α : Fin r → ℕ) :
    fullRandomField h b u (assembleFullDisorder r N (η₀, η)) (σ, α) =
      pathRandomField h b u η₀ (leafLabel η α) σ := by
  have hinit : ∀ q : Fin r, Fin.init (Fin.take (q.val + 1) q.isLt α) = Fin.take q.val q.isLt.le α :=
    fun q => funext fun i => by simp [Fin.init, Fin.take]
  have hlast : ∀ q : Fin r, (Fin.take (q.val + 1) q.isLt α) (Fin.last q.val) = α q :=
    fun q => congrArg α (Fin.ext (by simp))
  simp only [fullRandomField, fullHierarchicalField, fullPerturbTerm, assembleFullDisorder,
    pathRandomField, leafLabel_def]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
    rw [hinit q, hlast q]
  · refine tsum_congr fun p => congrArg _ (Finset.sum_congr rfl fun a _ =>
      congrArg _ (congrArg _ (Finset.sum_congr rfl fun q _ => ?_)))
    rw [hinit q, hlast q]

/-- The leaf spin partition function as a function of the path marks `θ : Fin r → VertexMark N`,
given fixed root data `(n, η₀, g)` (pattern count, root Gaussian mark, pattern vectors) and the
weights `m₀` of the spin configurations. -/
noncomputable def leafSpinPartition {𝒳 : Type*} (f : (Fin N → ℤˣ) → 𝒳 → ℝ)
    (m₀ : (Fin N → ℤˣ) → ℝ) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (n : ℕ) (η₀ : VertexMark N) (g : ℕ → 𝒳) (θ : Fin r → VertexMark N) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ σ : Fin N → ℤˣ,
    Real.exp (Real.log (m₀ σ) - N * h (Fin.last r) / 2 +
      pathRandomField h b u η₀ θ σ +
      ∑ j ∈ Finset.range n, f σ (g j)))

variable {𝒳 : Type*}

/-- The random field at spin `σ` is jointly measurable in the root mark and the path marks. -/
theorem measurable_pathRandomField_uncurry (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (σ : Fin N → ℤˣ) :
    Measurable fun p : VertexMark N × (Fin r → VertexMark N) =>
      pathRandomField h b u p.1 p.2 σ := by
  simp only [pathRandomField, dotProduct]
  refine Measurable.add (by fun_prop) (Measurable.tsum fun p => ?_)
  fun_prop

theorem measurable_pathRandomField (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (η₀ : VertexMark N) (σ : Fin N → ℤˣ) :
    Measurable fun θ : Fin r → VertexMark N => pathRandomField h b u η₀ θ σ :=
  (measurable_pathRandomField_uncurry h b u σ).comp (f := Prod.mk η₀) measurable_prodMk_left

/-- The leaf spin partition function is jointly measurable in the root mark and the path marks. -/
theorem measurable_leafSpinPartition_uncurry (f : (Fin N → ℤˣ) → 𝒳 → ℝ)
    (m₀ : (Fin N → ℤˣ) → ℝ) (h : Fin (r + 1) → ℝ)
    (b u : ℕ × ℕ → ℝ) (n : ℕ) (g : ℕ → 𝒳) :
    Measurable fun p : VertexMark N × (Fin r → VertexMark N) =>
      leafSpinPartition f m₀ h b u n p.1 g p.2 := by
  simp only [leafSpinPartition]
  refine ENNReal.measurable_ofReal.comp
    (Finset.measurable_sum _ fun σ _ => Real.measurable_exp.comp ?_)
  exact (measurable_const.add (measurable_pathRandomField_uncurry h b u σ)).add measurable_const

theorem measurable_leafSpinPartition (f : (Fin N → ℤˣ) → 𝒳 → ℝ)
    (m₀ : (Fin N → ℤˣ) → ℝ) (h : Fin (r + 1) → ℝ)
    (b u : ℕ × ℕ → ℝ) (n : ℕ) (η₀ : VertexMark N) (g : ℕ → 𝒳) :
    Measurable (leafSpinPartition f m₀ h b u n η₀ g) :=
  (measurable_leafSpinPartition_uncurry f m₀ h b u n g).comp (f := Prod.mk η₀)
    measurable_prodMk_left

/-- The leaf spin partition function along the branch `α` of a tree of vertex marks is measurable
in the root mark and the tree. -/
theorem measurable_leafSpinPartition_leafLabel (f : (Fin N → ℤˣ) → 𝒳 → ℝ)
    (m₀ : (Fin N → ℤˣ) → ℝ) (h : Fin (r + 1) → ℝ)
    (b u : ℕ × ℕ → ℝ) (n : ℕ) (g : ℕ → 𝒳) (α : Fin r → ℕ) :
    Measurable fun p : VertexMark N × ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N) =>
      leafSpinPartition f m₀ h b u n p.1 g (leafLabel p.2 α) :=
  (measurable_leafSpinPartition_uncurry f m₀ h b u n g).comp
    (f := fun p : VertexMark N × ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N) =>
      (p.1, leafLabel p.2 α))
    (measurable_fst.prodMk (measurable_leafLabel measurable_snd α))

theorem leafSpinPartition_pos (f : (Fin N → ℤˣ) → 𝒳 → ℝ)
    (m₀ : (Fin N → ℤˣ) → ℝ) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (n : ℕ) (η₀ : VertexMark N) (g : ℕ → 𝒳) (θ : Fin r → VertexMark N) :
    0 < leafSpinPartition f m₀ h b u n η₀ g θ :=
  ENNReal.ofReal_pos.2 (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

/-- For almost every root mark `η₀` (under `vertexMarkLaw[N]`), the leaf spin partition function
has finite `L¹`-integral over the path marks `θ ~ vertexMarkLaw[N]^r`. -/
theorem ae_lintegral_leafSpinPartition_lt_top (hN : N ≠ 0) {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (n : ℕ) (g : ℕ → 𝒳) :
    ∀ᵐ η₀ ∂vertexMarkLaw[N],
      ∫⁻ θ, leafSpinPartition f m₀ h b u n η₀ g θ
        ∂(Measure.pi fun _ : Fin r => vertexMarkLaw[N]) < ∞ := by
  -- by Tonelli's theorem it is enough to bound the integral over the root mark and the path marks,
  -- which are the marks on the path to the leaf `0` of the full tree
  have hmeas := measurable_leafSpinPartition_uncurry f m₀ h b u n g
  have hleaf : MeasurePreserving (fun η : (Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N =>
      leafLabel η (0 : Fin r → ℕ)) labelLaw(fun _ => vertexMarkLaw[N])
      (Measure.pi fun _ : Fin r => vertexMarkLaw[N]) :=
    ⟨measurable_leafLabel measurable_id 0, (hasLaw_leafLabel (η := id)
      (τ := fun _ : ℕ => vertexMarkLaw[N]) HasLaw.id (0 : Fin r → ℕ)).map_eq⟩
  have hpath := (MeasurePreserving.id vertexMarkLaw[N]).prod hleaf
  refine ae_lt_top hmeas.lintegral_prod_right' (ne_of_lt ?_)
  rw [← lintegral_prod _ hmeas.aemeasurable, ← hpath.lintegral_comp hmeas]
  have hexp : ∀ σ : Fin N → ℤˣ, Integrable (fun p => Real.exp (fullRandomField h b u
      (assembleFullDisorder r N p) (σ, 0)))
      (vertexMarkLaw[N].prod labelLaw(fun _ => vertexMarkLaw[N])) := fun σ => by
    have hint := (hasGaussianLaw_fullRandomField (r := r) hN h0 hm hb hb0 hu
      (σ, 0)).1.integrable_exp_mul_gaussianReal 1
    simp only [one_mul] at hint
    exact (measurePreserving_assembleFullDisorder r N).integrable_comp_of_integrable hint
  have hlog σ : Real.log (m₀ σ) ≤ 0 := Real.log_nonpos (hm₀.1 _).le
    ((Finset.single_le_sum (fun σ _ => (hm₀.1 σ).le) (Finset.mem_univ σ)).trans_eq hm₀.2)
  refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal
    (Finset.sum_le_sum fun σ _ => ?_)).trans_lt (integrable_finsetSum univ fun σ _ =>
      (hexp σ).const_mul (Real.exp (Real.log (m₀ σ) - N * h (Fin.last r) / 2 + n * C))
        ).lintegral_lt_top
  have hpat : ∑ j ∈ Finset.range n, f σ (g j) ≤ n * C :=
    (Finset.sum_le_sum fun j _ => (le_abs_self _).trans (hC _ _)).trans (by simp)
  rw [← Real.exp_add, fullRandomField_assembleFullDisorder]
  exact Real.exp_le_exp.2 (by dsimp only [Prod.map, id]; linarith [hlog σ])

end VertexMarkDecomposition

section FullCascadeOverlapInvariance

variable {r N : ℕ}
  {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

/-- **Summing out the spins.** Let the leaves have the weights `w`, and let `E` be an energy on the
pairs of a spin configuration and a leaf. Under the Gibbs measure on these pairs, two replicas share
at least `k` ancestors with the probability that belongs to the leaf weights
`w α * ∑ σ, exp (E (σ, α))`. -/
private theorem tsum_gibbs_pair_overlap_eq {S : Type*} [Fintype S] {w : (Fin r → ℕ) → ℝ≥0∞}
    (hW0 : ∑' α, w α ≠ 0) (hW : ∑' α, w α ≠ ∞) (E : S × (Fin r → ℕ) → ℝ) (k : ℕ) (hk : k ≤ r) :
    (∑' τ : Fin 2 → S × (Fin r → ℕ),
      (∏ j : Fin 2, ((w (τ j).2 / ∑' β, w β).toReal * Real.exp (E (τ j))) /
          ∑' x, (w x.2 / ∑' β, w β).toReal * Real.exp (E x)) *
      (if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0)) =
    ((∑' x : Fin k → ℕ,
        (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
          w α * ENNReal.ofReal (∑ σ : S, Real.exp (E (σ, α))) else 0) ^ 2) /
      (∑' α : Fin r → ℕ, w α * ENNReal.ofReal (∑ σ : S, Real.exp (E (σ, α)))) ^ 2).toReal := by
  let a : S × (Fin r → ℕ) → ℝ≥0∞ := fun x => w x.2 * ENNReal.ofReal (Real.exp (E x))
  -- the normalization of the weights cancels
  have hreal : ∀ x, (w x.2 / ∑' β, w β).toReal * Real.exp (E x) = (a x / ∑' β, w β).toReal :=
    fun x => by
      rw [ENNReal.mul_div_right_comm, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hratio : ∀ x, (a x / ∑' β, w β).toReal / ∑' x, (a x / ∑' β, w β).toReal =
      (a x / ∑' x, a x).toReal := fun x => by
    have hne : ∀ x, a x / ∑' β, w β ≠ ∞ := fun x => ENNReal.div_ne_top (ENNReal.mul_ne_top
      (ne_top_of_le_ne_top hW (le_tsum w x.2)) ENNReal.ofReal_ne_top) hW0
    rw [← ENNReal.tsum_toReal_eq hne, ← ENNReal.toReal_div]
    simp only [div_eq_mul_inv _ (∑' β, w β), ENNReal.tsum_mul_right]
    rw [ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.2 hW) (ENNReal.inv_ne_top.2 hW0)]
  -- the total weight of a leaf
  have hleaf : ∀ α, ∑' σ : S, a (σ, α) = w α * ENNReal.ofReal (∑ σ : S, Real.exp (E (σ, α))) :=
    fun α => by
      rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le,
        Finset.mul_sum]
  have hblock : ∀ x : Fin k → ℕ,
      (∑' y : S × (Fin r → ℕ), if Fin.take k hk y.2 = x then a y else 0) =
      ∑' α : Fin r → ℕ, if Fin.take k hk α = x then
        w α * ENNReal.ofReal (∑ σ : S, Real.exp (E (σ, α))) else 0 := fun x => by
    rw [tsum_prod', tsum_comm]
    refine tsum_congr fun α => ?_
    split_ifs
    exacts [hleaf α, tsum_zero]
  have htotal : ∑' x, a x = ∑' α : Fin r → ℕ, w α * ENNReal.ofReal (∑ σ : S, Real.exp (E (σ, α))) :=
    by rw [tsum_prod', tsum_comm]; exact tsum_congr hleaf
  have h := ENNReal.toReal_tsum_sq_tsum_ite_fiber_div a
    fun y : S × (Fin r → ℕ) => Fin.take k hk y.2
  simp only [hblock, htotal, Fin.take_eq_take_iff_le_prefixOverlap hk] at h
  simp only [hreal, hratio, htotal, h]

omit [MeasurableSpace 𝒳] in
/-- For a fixed cascade with a finite positive total weight, the disorder average of the
probability that two replicas share at least `k` ancestors, in terms of the root mark and the marks
of the other vertices. -/
private theorem integral_tsum_gibbs_pair_overlap_eq (f : (Fin N → ℤˣ) → 𝒳 → ℝ)
    (m₀ : (Fin N → ℤˣ) → ℝ) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    {u_c : (Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞} (hpos : ∀ α : Fin r → ℕ, ∏ i, leafLabel u_c α i ≠ 0)
    (hlt : ∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i < ∞)
    (n : ℕ) (g : ℕ → 𝒳) (k : ℕ) (hk : k ≤ r) :
    (∫ ω₁ : FullFieldDisorder r N × FullPerturbDisorder r N,
        ∑' τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ),
          (∏ j : Fin 2,
            (cascadeWeight(r, u_c; (τ j).2) * Real.exp (fullLeafEnergy f m₀ h b u n (ω₁, g) (τ j)))
    /
              ∑' x, cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f m₀ h b u n (ω₁, g) x)) *
          (if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0)
      ∂fullDisorderLaw[r, N]) =
      ∫ p : VertexMark N × ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N),
        ((∑' x : Fin k → ℕ,
            (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
              (∏ i, leafLabel u_c α i) * leafSpinPartition f m₀ h b u n p.1 g (leafLabel p.2 α)
            else 0) ^ 2) /
          (∑' α : Fin r → ℕ,
            (∏ i, leafLabel u_c α i) *
              leafSpinPartition f m₀ h b u n p.1 g (leafLabel p.2 α)) ^ 2).toReal
        ∂(vertexMarkLaw[N].prod labelLaw(fun _ => vertexMarkLaw[N])) := by
  have hW0 : ∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i ≠ 0 := fun h =>
    hpos 0 (tsum_eq_zero_iff.1 h 0)
  refine ((measurePreserving_assembleFullDisorder r N).integral_comp_of_aestronglyMeasurable
    (measurable_tsum_prod_div_mul (fun ω₁ x => cascadeWeight(r, u_c; x.2) *
      Real.exp (fullLeafEnergy f m₀ h b u n (ω₁, g) x)) (fun x => measurable_const.mul
        (Real.measurable_exp.comp (measurable_fullLeafEnergy_of_patterns f m₀ h b u n g x)))
      (fun τ _ => if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0) fun _ =>
        measurable_const).aestronglyMeasurable).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun ⟨η₀, η⟩ => ?_)
  refine (tsum_gibbs_pair_overlap_eq hW0 hlt.ne _ k hk).trans ?_
  simp only [leafSpinPartition, fullLeafEnergy, fullRandomField_assembleFullDisorder]

omit [MeasurableSpace 𝒳] in
/-- For every fixed `n : ℕ` and `g : ℕ → 𝒳`, the cascade-and-disorder average of the
full-cascade tree-overlap indicator `1{k ≤ prefixOverlap}` equals `1` if `k = 0` and
`1 - ζ (k - 1)` if `k ≥ 1`. -/
private theorem fullCascade_treeOverlap_ge_eq_fixed (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (n : ℕ) (g : ℕ → 𝒳) (k : ℕ) (hk : k ≤ r) :
    (∫ u_c, ∫ ω₁ : FullFieldDisorder r N × FullPerturbDisorder r N,
        ∑' τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ),
          (∏ j : Fin 2,
            (cascadeWeight(r, u_c; (τ j).2) * Real.exp (fullLeafEnergy f m₀ h b u n (ω₁, g) (τ j)))
    /
              ∑' x, cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f m₀ h b u n (ω₁, g) x)) *
          (if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0)
      ∂fullDisorderLaw[r, N] ∂cascadeLaw(ζ)) =
      if k = 0 then 1 else 1 - ζ (k - 1) := by
  let R : VertexMark N → ((Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞) ×
      ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N) → ℝ := fun η₀ z =>
    ((∑' x : Fin k → ℕ,
        (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
          (∏ i, leafLabel z.1 α i) * leafSpinPartition f m₀ h b u n η₀ g (leafLabel z.2 α)
        else 0) ^ 2) /
      (∑' α : Fin r → ℕ,
        (∏ i, leafLabel z.1 α i) * leafSpinPartition f m₀ h b u n η₀ g (leafLabel z.2 α)) ^
          2).toReal
  have hR_int : Integrable (fun q : ((Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞) ×
      (VertexMark N × ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N)) => R q.2.1 (q.1, q.2.2))
      (cascadeLaw(ζ).prod (vertexMarkLaw[N].prod labelLaw(fun _ => vertexMarkLaw[N]))) := by
    have hw (α : Fin r → ℕ) : Measurable fun q : ((Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞) ×
        (VertexMark N × ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N)) =>
          (∏ i, leafLabel q.1 α i) * leafSpinPartition f m₀ h b u n q.2.1 g (leafLabel q.2.2 α) :=
      (by fun_prop : Measurable fun q : ((Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞) ×
        (VertexMark N × ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N)) =>
          ∏ i, leafLabel q.1 α i).mul
        ((measurable_leafSpinPartition_leafLabel f m₀ h b u n g α).comp measurable_snd)
    have hm := Measurable.tsum_sq_tsum_ite_fiber_div hw fun α => Fin.take k hk α
    refine .of_bound hm.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ennreal_block_sq_div_le_one _ k hk
  -- summing out the spins, and passing to the marks of the vertices
  refine (integral_congr_ae ((ae_cascade_pos_and_tsum_lt_top hζ0 hζ1 hmono
    (HasLaw.id (μ := cascadeLaw(ζ)))).mono fun u_c hu_c =>
      integral_tsum_gibbs_pair_overlap_eq f m₀ h b u hu_c.1 hu_c.2 n g k hk)).trans
        (hR_int.integral_integral_prod_left_comm.trans ?_)
  -- for almost every root mark the other marks tilt the cascade
  refine (integral_congr_ae
    ((ae_lintegral_leafSpinPartition_lt_top hN hC hm₀ h0 hm hb hb0 hu n g).mono
    fun η₀ hfin => integral_tilted_cascade_block_sq_div_eq (τ := fun _ => vertexMarkLaw[N]) hζ0 hζ1
      hmono (measurable_leafSpinPartition f m₀ h b u n η₀ g)
        (leafSpinPartition_pos f m₀ h b u n η₀ g)
      hfin HasLaw.id k hk)).trans ?_
  rw [integral_const, probReal_univ, one_smul]

/-- **Tree-overlap law of the full-cascade enriched model** (OpenAI 2026, Eq. (5.5)):
for every `N ≠ 0`, `t`, monotone `h` with `0 ≤ h 0`, summable `b ≥ 0`, bounded `|u| ≤ K`,
and `k ≤ r`, the expected full-cascade Gibbs probability that two independent replicas have tree
overlap at least `k` equals `1` if `k = 0` and `1 - ζ (k - 1)` if `k ≥ 1`. -/
theorem fullCascade_treeOverlap_ge_eq (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (t : ℝ) (k : ℕ) (hk : k ≤ r) :
    (∫ u_c, ∫ n : ℕ, ∫ ω, ∑' τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ),
        (∏ j : Fin 2,
          (cascadeWeight(r, u_c; (τ j).2) * Real.exp (fullLeafEnergy f m₀ h b u n ω (τ j))) /
            ∑' x, cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f m₀ h b u n ω x)) *
        (if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0)
      ∂fullEnrichedLaw[r, N, ρ]
      ∂poissonMeasure (N * t).toNNReal ∂cascadeLaw(ζ)) =
      if k = 0 then 1 else 1 - ζ (k - 1) := by
  set P := fullDisorderLaw[r, N].prod patternSeqLaw[ρ]
  let F : ((Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞) → ℕ →
      (FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳) → ℝ :=
    fun u_c n ω =>
      ∑' τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ),
        (∏ j : Fin 2,
          (cascadeWeight(r, u_c; (τ j).2) * Real.exp (fullLeafEnergy f m₀ h b u n ω (τ j))) /
            ∑' x, cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f m₀ h b u n ω x)) *
        (if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0)
  have hmeas_W : ∀ (n : ℕ) (x : (Fin N → ℤˣ) × (Fin r → ℕ)),
      Measurable fun p : (((Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞) ×
        ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳))) =>
        cascadeWeight(r, p.1; x.2) * Real.exp (fullLeafEnergy f m₀ h b u n p.2 x) := fun n x => by
    have hcw : Measurable fun u_c : (Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞ =>
      cascadeWeight(r, u_c; x.2) := by fun_prop
    exact (hcw.comp measurable_fst).mul (Real.measurable_exp.comp
      ((measurable_fullLeafEnergy hf m₀ h b u n x).comp measurable_snd))
  have hmeas_F : ∀ n : ℕ, Measurable fun p : (((Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞) ×
      ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳))) => F p.1 n p.2 := fun n =>
    measurable_tsum_prod_div_mul _ (hmeas_W n)
      (fun τ _ => if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0)
      fun _ => measurable_const
  have hF_bound : ∀ u_c n ω, |F u_c n ω| ≤ 1 := fun u_c n ω =>
    abs_tsum_prod_div_mul_le_of_nonneg
      (W := fun x => cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f m₀ h b u n ω x))
      (fun x => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) zero_le_one
      fun _ => by split_ifs <;> norm_num
  have hint_un : Integrable (fun p : ((Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞) × ℕ =>
      ∫ ω, F p.1 p.2 ω ∂P) (cascadeLaw(ζ).prod (poissonMeasure (N * t).toNNReal)) := by
    have hm : Measurable fun p : ((Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞) × ℕ => ∫ ω, F p.1 p.2 ω ∂P :=
      measurable_from_prod_countable_left fun n =>
        (hmeas_F n).stronglyMeasurable.integral_prod_right.measurable
    exact .of_bound hm.aemeasurable.aestronglyMeasurable 1 (ae_of_all _ fun p =>
      norm_integral_le_of_forall_norm_le zero_le_one fun ω =>
        (Real.norm_eq_abs (F p.1 p.2 ω)).trans_le (hF_bound p.1 p.2 ω))
  refine (integral_integral_swap hint_un).trans ?_
  have hstep_n : ∀ n : ℕ, ∫ u_c, ∫ ω, F u_c n ω ∂P ∂cascadeLaw(ζ) =
      if k = 0 then 1 else 1 - ζ (k - 1) := fun n => by
    rw [Integrable.integral_integral_prod_eq_integral_integral_integral
      (f := fun q => F q.1 n q.2) (.of_bound (hmeas_F n).aemeasurable.aestronglyMeasurable 1
        (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hF_bound _ _ _))]
    refine (integral_congr_ae (ae_of_all _ fun g =>
      fullCascade_treeOverlap_ge_eq_fixed hN hζ0 hζ1 hmono hC hm₀ h0 hm hb hb0 hu n g k hk)).trans
        ?_
    rw [integral_const, probReal_univ, one_smul]
  refine (integral_congr_ae (ae_of_all _ hstep_n)).trans ?_
  rw [integral_const, probReal_univ, one_smul]

/-- **Tree-overlap law of the finite-leaf enriched model** (OpenAI 2026, Eq. (5.5), up to the
truncation): as the leaf set `L` grows to `ℕ^r`, the expected Gibbs probability that two replicas
of the model with the truncated cascade weights share at least `k` ancestors tends to `1` if
`k = 0` and to `1 - ζ (k - 1)` if `k ≥ 1`. -/
theorem tendsto_cascade_treeOverlap_ge (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (t : ℝ) (k : ℕ) (hk : k ≤ r) :
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ u_c, ∫ n : ℕ, ∫ ω, ∫ τ : Fin 2 → (Fin N → ℤˣ) × L,
            (if k ≤ (Fin.prefixOverlap (τ 0).2.val (τ 1).2.val).val then (1 : ℝ) else 0)
          ∂(Measure.pi fun _ : Fin 2 =>
              enrichedGibbs[N, f, configWeight[m₀, L, u_c], h, b, u, n, ω])
          ∂enrichedLaw[N, L, ρ] ∂poissonMeasure (N * t).toNNReal ∂cascadeLaw(ζ))
      atTop (𝓝 (if k = 0 then 1 else 1 - ζ (k - 1))) := by
  have hlim := tendsto_cascade_integral_gibbs_replica (ρ := ρ) (J := Fin 2) hN hζ0 hζ1 hmono hf hC
    hm₀
    h0 hm hb hb0 hu t (Φ := fun τ => if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then 1 else 0)
    (M := 1) fun _ => by split_ifs <;> norm_num
  rw [fullCascade_treeOverlap_ge_eq hN hζ0 hζ1 hmono hf hC hm₀ h0 hm hb hb0 hu t k hk] at hlim
  exact hlim

end FullCascadeOverlapInvariance

end SpinGlasses
