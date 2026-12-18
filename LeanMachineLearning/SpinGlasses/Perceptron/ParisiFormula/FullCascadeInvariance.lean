/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.InfinitePiZip
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.GhirlandaGuerra
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.ParisiRecursion
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeTruncationLimit

/-!
# Full-cascade invariance for the enriched model (Eq. (5.5) and Lemma 5.2)

For the full-tree enriched model introduced in `CascadeTruncationLimit.lean`, the hierarchical
magnetic field `z(γ)` and the vertex-indexed joint-monomial perturbations `Y_p(σ, γ)` factor
into a root Gaussian mark `η₀ : VertexMark N` and an independent tree of non-root vertex marks
`η : (Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N` with law `labelLaw(fun _ => vertexMarkLaw N)`.

Conditioning on the root data `(n, η₀, g)` (pattern count, root mark, and patterns), the leaf
spin partition function `Z_spin(α) = ∑_σ exp(fullLeafEnergy ... (σ, α))` depends only on the
path marks `leafLabel η α` along the branch to `α`. Applying the Parisi recursion invariance of
the Ruelle cascade (`ParisiRecursion.lean`) yields:

* `SpinGlasses.fullCascade_treeOverlap_ge_eq` (OpenAI 2026, Eq. (5.5)): for every `k ≤ r`,
  the expected full-cascade Gibbs probability that two independent leaves share at least `k`
  ancestors equals `1` if `k = 0` and `1 - ζ (k - 1)` if `k ≥ 1`, independently of `(t, h, u)`.
* `SpinGlasses.variance_fullCascade_logPartition_le` (OpenAI 2026, Lemma 5.2): the variance of
  the full-cascade enriched log-partition function `L_N` over the cascade weights, hierarchical
  fields, perturbations, and Poisson patterns is bounded by
  `4 Var[log ∑_α ∏_i u_i(α)] + N h_r + K² ∑_p b_p² + 3 C² (N t)`, giving `Var[P_N] ≤ C_H / N`
  uniformly on `h_r ≤ H`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.1, Eq. (5.5) and
  Lemma 5.2.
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
noncomputable def vertexMarkLaw (N : ℕ) : Measure (VertexMark N) :=
  (Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
    (Measure.infinitePi fun p : ℕ × ℕ => Measure.pi fun _ : Fin p.1 → Fin N => gaussianReal 0 1)

instance instIsProbabilityMeasure_vertexMarkLaw (N : ℕ) : IsProbabilityMeasure (vertexMarkLaw N) := by
  unfold vertexMarkLaw
  infer_instance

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

/-- `assembleFullDisorder r N` pushes `vertexMarkLaw N ⊗ labelLaw(fun _ => vertexMarkLaw N)`
to `fullFieldLaw[r, N] ⊗ fullPerturbLaw[r, N]`. -/
theorem measurePreserving_assembleFullDisorder (r N : ℕ) :
    MeasurePreserving (assembleFullDisorder r N)
      ((vertexMarkLaw N).prod labelLaw(fun _ => vertexMarkLaw N))
      ((fullFieldLaw[r, N]).prod (fullPerturbLaw[r, N])) := by
  let toTree : VertexMark N × ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N) →
      FullTreeIndex r → VertexMark N :=
    fun p k => match k with
      | none => p.1
      | some ⟨q, x⟩ => p.2 ⟨q.val, Fin.init x⟩ (x (Fin.last q.val))
  have hmp_toTree : MeasurePreserving toTree
      ((vertexMarkLaw N).prod labelLaw(fun _ => vertexMarkLaw N))
      (Measure.infinitePi fun _ : FullTreeIndex r => vertexMarkLaw N) := by
    have hcurry : MeasurePreserving
        (fun f : (Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N =>
          fun v : Σ q : Fin r, Fin (q.val + 1) → ℕ =>
            f ⟨v.1.val, Fin.init v.2⟩ (v.2 (Fin.last v.1.val)))
        labelLaw(fun _ => vertexMarkLaw N)
        (Measure.infinitePi fun _ : Σ q : Fin r, Fin (q.val + 1) → ℕ => vertexMarkLaw N) := by
      have h1 : MeasurePreserving
          (fun f : (Σ l : ℕ, Fin l → ℕ) × ℕ → VertexMark N =>
            fun (v : Σ l : ℕ, Fin l → ℕ) (n : ℕ) => f (v, n))
          (Measure.infinitePi fun _ : (Σ l : ℕ, Fin l → ℕ) × ℕ => vertexMarkLaw N)
          labelLaw(fun _ => vertexMarkLaw N) :=
        ⟨by fun_prop, Measure.infinitePi_map_curry (fun _ _ => vertexMarkLaw N)⟩
      have h2 := Measure.measurePreserving_comp_infinitePi (vertexMarkLaw N)
        (f := fun v : Σ q : Fin r, Fin (q.val + 1) → ℕ =>
          ((⟨v.1.val, Fin.init v.2⟩ : Σ l : ℕ, Fin l → ℕ), v.2 (Fin.last v.1.val)))
        (by
          rintro ⟨q₁, x₁⟩ ⟨q₂, x₂⟩ h
          simp only [Prod.mk.injEq, Sigma.mk.inj_iff] at h
          obtain ⟨⟨hq, hinit⟩, hlast⟩ := h
          have hq' : q₁ = q₂ := Fin.ext hq
          subst hq'
          have hinit' : Fin.init x₁ = Fin.init x₂ := eq_of_heq hinit
          congr 1
          ext i
          refine Fin.lastCases hlast (fun j => congrFun hinit' j) i)
      refine ⟨by fun_prop, ?_⟩
      rw [← h1.map_eq, Measure.map_map (by fun_prop) h1.measurable]
      exact h2.map_eq
    have hopt : MeasurePreserving
        (fun p : VertexMark N × ((Σ q : Fin r, Fin (q.val + 1) → ℕ) → VertexMark N) =>
          fun k : FullTreeIndex r => match k with
            | none => p.1
            | some v => p.2 v)
        ((vertexMarkLaw N).prod
          (Measure.infinitePi fun _ : Σ q : Fin r, Fin (q.val + 1) → ℕ => vertexMarkLaw N))
        (Measure.infinitePi fun _ : FullTreeIndex r => vertexMarkLaw N) := by
      have hmeas_opt : Measurable fun p : VertexMark N ×
          ((Σ q : Fin r, Fin (q.val + 1) → ℕ) → VertexMark N) =>
          fun k : FullTreeIndex r => match k with
            | none => p.1
            | some v => p.2 v := by
        refine measurable_pi_iff.2 fun k => ?_
        cases k with
        | none => exact measurable_fst
        | some v => exact (measurable_pi_apply v).comp measurable_snd
      refine ⟨hmeas_opt, ?_⟩
      have hsplit := Measure.map_infinitePi_pair_of_disjoint
        (ν := fun _ : FullTreeIndex r => vertexMarkLaw N)
        (f := fun _ : Unit => (none : FullTreeIndex r))
        (g := (Option.some : (Σ q : Fin r, Fin (q.val + 1) → ℕ) → FullTreeIndex r))
        (fun _ _ _ => rfl) (Option.some_injective _)
        (Set.disjoint_range_iff.2 fun _ _ => by simp)
      have hunit : MeasurePreserving (fun f : Unit → VertexMark N => f ())
          (Measure.infinitePi fun _ : Unit => vertexMarkLaw N) (vertexMarkLaw N) :=
        ⟨measurable_pi_apply (), (hasLaw_eval_infinitePi _ ()).map_eq⟩
      have hpair : MeasurePreserving
          (fun g : FullTreeIndex r → VertexMark N => (g none, fun v => g (some v)))
          (Measure.infinitePi fun _ : FullTreeIndex r => vertexMarkLaw N)
          ((vertexMarkLaw N).prod
            (Measure.infinitePi fun _ : Σ q : Fin r, Fin (q.val + 1) → ℕ => vertexMarkLaw N)) :=
        (hunit.prod (MeasurePreserving.id _)).comp ⟨by fun_prop, hsplit⟩
      rw [← hpair.map_eq, Measure.map_map hmeas_opt hpair.measurable]
      have hid : (fun p : VertexMark N × ((Σ q : Fin r, Fin (q.val + 1) → ℕ) → VertexMark N) =>
          fun k : FullTreeIndex r => match k with | none => p.1 | some v => p.2 v) ∘
          (fun g : FullTreeIndex r → VertexMark N => (g none, fun v => g (some v))) = id := by
        funext g k; cases k <;> rfl
      rw [hid, Measure.map_id]
    have hcomp := hopt.comp ((MeasurePreserving.id _).prod hcurry)
    have hfun : ((fun p : VertexMark N × ((Σ q : Fin r, Fin (q.val + 1) → ℕ) → VertexMark N) =>
        fun k : FullTreeIndex r => match k with | none => p.1 | some v => p.2 v) ∘
        Prod.map id (fun f v => f ⟨v.1.val, Fin.init v.2⟩ (v.2 (Fin.last v.1.val)))) = toTree := by
      funext p k; cases k <;> rfl
    rwa [hfun] at hcomp
  have hunzip : MeasurePreserving
      (fun g : FullTreeIndex r → VertexMark N => (fun k => (g k).1, fun k => (g k).2))
      (Measure.infinitePi fun _ : FullTreeIndex r => vertexMarkLaw N)
      ((fullFieldLaw[r, N]).prod
        (Measure.infinitePi fun _ : FullTreeIndex r =>
          Measure.infinitePi fun p : ℕ × ℕ => Measure.pi fun _ : Fin p.1 → Fin N =>
            gaussianReal 0 1)) := by
    have hzip : MeasurePreserving
        (fun p : FullFieldDisorder r N ×
            (FullTreeIndex r → ∀ p : ℕ × ℕ, (Fin p.1 → Fin N) → ℝ) =>
          fun k => (p.1 k, p.2 k))
        ((fullFieldLaw[r, N]).prod
          (Measure.infinitePi fun _ : FullTreeIndex r =>
            Measure.infinitePi fun p : ℕ × ℕ => Measure.pi fun _ : Fin p.1 → Fin N =>
              gaussianReal 0 1))
        (Measure.infinitePi fun _ : FullTreeIndex r => vertexMarkLaw N) :=
      ⟨by fun_prop, Measure.infinitePi_prod_map_zip _ _⟩
    refine ⟨by fun_prop, ?_⟩
    rw [← hzip.map_eq, Measure.map_map (by fun_prop) hzip.measurable]
    have hid : (fun g : FullTreeIndex r → VertexMark N => (fun k => (g k).1, fun k => (g k).2)) ∘
        (fun p : FullFieldDisorder r N ×
            (FullTreeIndex r → ∀ p : ℕ × ℕ, (Fin p.1 → Fin N) → ℝ) =>
          fun k => (p.1 k, p.2 k)) = id := by
      funext ⟨_, _⟩; rfl
    rw [hid, Measure.map_id]
  have hswap : MeasurePreserving
      (fun g : FullTreeIndex r → ∀ p : ℕ × ℕ, (Fin p.1 → Fin N) → ℝ =>
        fun (p : ℕ × ℕ) (q : (Fin p.1 → Fin N) × FullTreeIndex r) => g q.2 p q.1)
      (Measure.infinitePi fun _ : FullTreeIndex r =>
        Measure.infinitePi fun p : ℕ × ℕ => Measure.pi fun _ : Fin p.1 → Fin N =>
          gaussianReal 0 1)
      (fullPerturbLaw[r, N]) := by
    let I₁ := FullTreeIndex r × (Σ p : ℕ × ℕ, Fin p.1 → Fin N)
    let I₂ := Σ p : ℕ × ℕ, (Fin p.1 → Fin N) × FullTreeIndex r
    have h1 : MeasurePreserving
        (fun f : I₁ → ℝ => fun k p a => f (k, ⟨p, a⟩))
        (Measure.infinitePi fun _ : I₁ => gaussianReal 0 1)
        (Measure.infinitePi fun _ : FullTreeIndex r =>
          Measure.infinitePi fun p : ℕ × ℕ => Measure.pi fun _ : Fin p.1 → Fin N =>
            gaussianReal 0 1) := by
      have ha : MeasurePreserving
          (fun f : (Σ p : ℕ × ℕ, Fin p.1 → Fin N) → ℝ => fun p a => f ⟨p, a⟩)
          (Measure.infinitePi fun _ : Σ p : ℕ × ℕ, Fin p.1 → Fin N => gaussianReal 0 1)
          (Measure.infinitePi fun p : ℕ × ℕ => Measure.pi fun _ : Fin p.1 → Fin N =>
            gaussianReal 0 1) := by
        have := Measure.infinitePi_map_piCurry
          (μ := fun (p : ℕ × ℕ) (_ : Fin p.1 → Fin N) => gaussianReal 0 1)
        simp only [Measure.infinitePi_eq_pi] at this
        exact ⟨by fun_prop, this⟩
      have hb : MeasurePreserving
          (fun f : I₁ → ℝ => fun k s => f (k, s))
          (Measure.infinitePi fun _ : I₁ => gaussianReal 0 1)
          (Measure.infinitePi fun _ : FullTreeIndex r =>
            Measure.infinitePi fun _ : Σ p : ℕ × ℕ, Fin p.1 → Fin N => gaussianReal 0 1) :=
        ⟨by fun_prop, Measure.infinitePi_map_curry (fun _ _ => gaussianReal 0 1)⟩
      exact (measurePreserving_piMap_infinitePi (fun _ => ha)).comp hb
    have h2 : MeasurePreserving
        (fun f : I₂ → ℝ => fun p q => f ⟨p, q⟩)
        (Measure.infinitePi fun _ : I₂ => gaussianReal 0 1)
        (fullPerturbLaw[r, N]) :=
      ⟨by fun_prop, Measure.infinitePi_map_piCurry
        (μ := fun (p : ℕ × ℕ) (_ : (Fin p.1 → Fin N) × FullTreeIndex r) => gaussianReal 0 1)⟩
    have heq : MeasurePreserving
        (fun f : I₁ → ℝ => fun s : I₂ => f (s.2.2, ⟨s.1, s.2.1⟩))
        (Measure.infinitePi fun _ : I₁ => gaussianReal 0 1)
        (Measure.infinitePi fun _ : I₂ => gaussianReal 0 1) :=
      Measure.measurePreserving_comp_infinitePi (gaussianReal 0 1)
        (f := fun s : I₂ => ((s.2.2, ⟨s.1, s.2.1⟩) : I₁)) (by
          rintro ⟨p₁, a₁, k₁⟩ ⟨p₂, a₂, k₂⟩ h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, hs⟩ := h
          have hp : p₁ = p₂ := congrArg Sigma.fst hs
          subst hp
          have ha : a₁ = a₂ := eq_of_heq (Sigma.mk.inj hs).2
          subst ha; rfl)
    refine ⟨by fun_prop, ?_⟩
    rw [← h1.map_eq, Measure.map_map (by fun_prop) h1.measurable]
    exact (h2.comp heq).map_eq
  have hcomp := ((MeasurePreserving.id _).prod hswap).comp (hunzip.comp hmp_toTree)
  have hfun : ((Prod.map id fun g p q => g q.2 p q.1) ∘
      (fun g : FullTreeIndex r → VertexMark N => (fun k => (g k).1, fun k => (g k).2)) ∘
      toTree) = assembleFullDisorder r N := by
    funext ⟨η₀, η⟩
    refine Prod.ext (funext fun k => by cases k <;> rfl)
      (funext fun m => funext fun ⟨a, k⟩ => by cases k <;> rfl)
  rwa [hfun] at hcomp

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
given fixed root data `(n, η₀, g)` (pattern count, root Gaussian mark, pattern vectors). -/
noncomputable def leafSpinPartition (f : ℝ → ℝ) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (n : ℕ) (η₀ : VertexMark N) (g : ℕ → Fin N → ℝ) (θ : Fin r → VertexMark N) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ σ : Fin N → ℤˣ,
    Real.exp (-Real.log (2 ^ N) - N * h (Fin.last r) / 2 +
      pathRandomField h b u η₀ θ σ +
      ∑ j ∈ Finset.range n, f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ⬝ᵥ g j)))

theorem measurable_pathRandomField (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (η₀ : VertexMark N) (σ : Fin N → ℤˣ) :
    Measurable fun θ : Fin r → VertexMark N => pathRandomField h b u η₀ θ σ := by
  unfold pathRandomField
  refine (measurable_const.add (Finset.measurable_sum _ fun q _ => ?_)).add ?_
  · simp only [dotProduct]
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul ((measurable_pi_apply i).comp
        (measurable_fst.comp (measurable_pi_apply q)))
  · refine Measurable.tsum fun p => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun a _ => measurable_const.mul ?_
    exact measurable_const.add (Finset.measurable_sum _ fun q _ =>
      measurable_const.mul ((measurable_pi_apply a).comp
        ((measurable_pi_apply p).comp (measurable_snd.comp (measurable_pi_apply q)))))

theorem measurable_leafSpinPartition (f : ℝ → ℝ) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (n : ℕ) (η₀ : VertexMark N) (g : ℕ → Fin N → ℝ) :
    Measurable (leafSpinPartition f h b u n η₀ g) := by
  unfold leafSpinPartition
  refine ENNReal.measurable_ofReal.comp
    (Finset.measurable_sum _ fun σ _ => Real.measurable_exp.comp ?_)
  exact (measurable_const.add (measurable_pathRandomField h b u η₀ σ)).add measurable_const

theorem leafSpinPartition_pos (f : ℝ → ℝ) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (n : ℕ) (η₀ : VertexMark N) (g : ℕ → Fin N → ℝ) (θ : Fin r → VertexMark N) :
    0 < leafSpinPartition f h b u n η₀ g θ :=
  ENNReal.ofReal_pos.2 (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

/-- For almost every root mark `η₀` (under `vertexMarkLaw N`), the leaf spin partition function
has finite `L¹`-integral over the path marks `θ ~ (vertexMarkLaw N)^r`. -/
theorem ae_lintegral_leafSpinPartition_lt_top (hN : N ≠ 0) {f : ℝ → ℝ}
    {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (n : ℕ) (g : ℕ → Fin N → ℝ) :
    ∀ᵐ η₀ ∂vertexMarkLaw N,
      ∫⁻ θ, leafSpinPartition f h b u n η₀ g θ
        ∂(Measure.pi fun _ : Fin r => vertexMarkLaw N) < ∞ := by
  -- Use Tonelli on `vertexMarkLaw N ⊗ (vertexMarkLaw N)^r` and compare with the Gaussian
  -- exponential moment of `fullRandomField` at leaf `α₀ = fun _ => 0`!
  let α₀ : Fin r → ℕ := fun _ => 0
  have hmp_path : MeasurePreserving
      (fun p : VertexMark N × ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N) =>
        (p.1, leafLabel p.2 α₀))
      ((vertexMarkLaw N).prod labelLaw(fun _ => vertexMarkLaw N))
      ((vertexMarkLaw N).prod (Measure.pi fun _ : Fin r => vertexMarkLaw N)) := by
    have h1 : MeasurePreserving
        (fun η : (Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N => leafLabel η α₀)
        labelLaw(fun _ => vertexMarkLaw N)
        (Measure.pi fun _ : Fin r => vertexMarkLaw N) := by
      have ha : MeasurePreserving
          (fun f : (Σ l : ℕ, Fin l → ℕ) × ℕ → VertexMark N =>
            fun (v : Σ l : ℕ, Fin l → ℕ) (m : ℕ) => f (v, m))
          (Measure.infinitePi fun _ : (Σ l : ℕ, Fin l → ℕ) × ℕ => vertexMarkLaw N)
          labelLaw(fun _ => vertexMarkLaw N) :=
        ⟨by fun_prop, Measure.infinitePi_map_curry (fun _ _ => vertexMarkLaw N)⟩
      have hb' := Measure.measurePreserving_restrict_infinitePi (vertexMarkLaw N)
        (f := fun q : Fin r => ((⟨q.val, Fin.take q.val q.isLt.le α₀⟩ : Σ l : ℕ, Fin l → ℕ), α₀ q))
        (by
          intro q₁ q₂ hq
          simp only [Prod.mk.injEq, Sigma.mk.inj_iff] at hq
          exact Fin.ext hq.1.1)
      refine ⟨by fun_prop, ?_⟩
      rw [← ha.map_eq, Measure.map_map (by fun_prop) ha.measurable]
      exact hb'.map_eq
    exact (MeasurePreserving.id _).prod h1
  have hmeas_prod : Measurable fun p : VertexMark N × (Fin r → VertexMark N) =>
      leafSpinPartition f h b u n p.1 g p.2 := by
    unfold leafSpinPartition pathRandomField
    refine ENNReal.measurable_ofReal.comp
      (Finset.measurable_sum _ fun σ _ => Real.measurable_exp.comp ?_)
    refine (measurable_const.add ?_).add measurable_const
    refine Measurable.add (Measurable.add ?_ (Finset.measurable_sum _ fun q _ => ?_)) ?_
    · simp only [dotProduct]
      exact Finset.measurable_sum _ fun i _ =>
        measurable_const.mul ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
    · simp only [dotProduct]
      exact Finset.measurable_sum _ fun i _ =>
        measurable_const.mul ((measurable_pi_apply i).comp
          (measurable_fst.comp ((measurable_pi_apply q).comp measurable_snd)))
    · refine Measurable.tsum fun m => measurable_const.mul ?_
      refine Finset.measurable_sum _ fun a _ => measurable_const.mul ?_
      have h1 : Measurable fun p : VertexMark N × (Fin r → VertexMark N) => p.1.2 m a :=
        (measurable_pi_apply a).comp ((measurable_pi_apply m).comp
          (measurable_snd.comp measurable_fst))
      have h2 : ∀ q : Fin r,
          Measurable fun p : VertexMark N × (Fin r → VertexMark N) => (p.2 q).2 m a := fun q =>
        (measurable_pi_apply a).comp ((measurable_pi_apply m).comp
          (measurable_snd.comp ((measurable_pi_apply q).comp measurable_snd)))
      exact (measurable_const.mul h1).add
        (Finset.measurable_sum _ fun q _ => measurable_const.mul (h2 q))
  -- Show the double lintegral is `< ∞`, then use `ae_lt_top`!
  have htot : ∫⁻ η₀, ∫⁻ θ, leafSpinPartition f h b u n η₀ g θ
      ∂(Measure.pi fun _ : Fin r => vertexMarkLaw N) ∂vertexMarkLaw N < ∞ := by
    rw [← lintegral_prod _ hmeas_prod.aemeasurable, ← hmp_path.map_eq,
      lintegral_map hmeas_prod hmp_path.measurable]
    have hpat_le : ∀ σ : Fin N → ℤˣ,
        ∑ j ∈ Finset.range n,
          f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ⬝ᵥ g j) ≤ n * (C : ℝ) :=
      fun σ => (Finset.sum_le_sum fun j _ => (le_abs_self _).trans (hC _)).trans (by simp)
    let c₀ : ℝ := -Real.log (2 ^ N) - N * h (Fin.last r) / 2 + n * (C : ℝ)
    have hpt : ∀ p : VertexMark N × ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N),
        leafSpinPartition f h b u n p.1 g (leafLabel p.2 α₀) ≤
          ∑ σ : Fin N → ℤˣ, ENNReal.ofReal (Real.exp c₀) *
            ENNReal.ofReal (Real.exp (fullRandomField h b u (assembleFullDisorder r N p) (σ, α₀))) :=
      fun p => by
        simp only [leafSpinPartition, ← fullRandomField_assembleFullDisorder]
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by dsimp [c₀]; linarith [hpat_le σ]))
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    have hmp := measurePreserving_assembleFullDisorder r N
    have hint_σ : ∀ σ : Fin N → ℤˣ, Integrable (fun p => Real.exp (fullRandomField h b u
        (assembleFullDisorder r N p) (σ, α₀)))
        ((vertexMarkLaw N).prod labelLaw(fun _ => vertexMarkLaw N)) := fun σ => by
      have hG := (hasGaussianLaw_fullRandomField (r := r) hN h0 hm hb hb0 hu (σ, α₀)).1
      have hint := integrable_exp_mul_of_hasGaussianLaw hG 1
      simp only [one_mul] at hint
      exact hmp.integrable_comp_of_integrable hint
    rw [lintegral_finsetSum' _ fun σ _ => ((hint_σ σ).aemeasurable.ennreal_ofReal).const_mul _]
    refine ENNReal.sum_lt_top.2 fun σ _ => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_σ σ)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  exact ae_lt_top hmeas_prod.lintegral_prod_right' htot.ne

end VertexMarkDecomposition

section FullCascadeOverlapInvariance

variable {r N : ℕ}

/-- **Untitled cascade block-sum identity** (Panchenko, Eq. (2.82)):
the expected probability that two independent leaves of the depth-`r` Ruelle cascade share at
least `k` ancestors equals `1` if `k = 0` and `1 - ζ (k - 1)` if `1 ≤ k ≤ r`. -/
theorem integral_cascade_block_sq_div_eq {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    (k : ℕ) (hk : k ≤ r) :
    ∫ u_c,
      ((∑' x : Fin k → ℕ,
          (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
            ∏ i, leafLabel u_c α i else 0) ^ 2) /
        (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i) ^ 2).toReal ∂cascadeLaw(ζ) =
      if k = 0 then 1 else 1 - ζ (k - 1) := by
  obtain ⟨G, hG_markov, hG_eq⟩ := exists_kernel_cascade (r := r) hζ0 hζ1 hmono
  let Λ : Measure (ℕ → ℕ → Fin (r + 1)) :=
    (cascadeLaw(ζ).bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => Fin.prefixOverlap (σ l) (σ l')
  have htsum := integral_cascade_array_eq_tsum r G.measurable hG_eq (Λ := Λ) rfl (m := 2)
    (fun M => if k ≤ (M 0 1).val then (1 : ℝ) else 0)
  have hLHS_eq : ∫ R, (if k ≤ (R 0 1).val then (1 : ℝ) else 0) ∂Λ =
      if k = 0 then 1 else 1 - ζ (k - 1) := by
    have : IsProbabilityMeasure Λ := isProbabilityMeasure_of_eq_map_bind G.measurable rfl
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [probReal_univ]
    · simp only [hk0, ↓reduceIte]
      have hk' : k - 1 < r := by omega
      have h1 := measureReal_cascade_lt_overlap r G.measurable hG_eq (Λ := Λ) rfl hζ0 hζ1 hmono
        HasLaw.id ⟨k - 1, hk'⟩
      rw [← h1, ← integral_indicator_one]
      · refine integral_congr_ae (.of_forall fun R => ?_)
        simp only [Set.indicator, Set.mem_ofPred_eq]
        have : k ≤ (R 0 1).val ↔ k - 1 < (R 0 1).val := by omega
        simp [this]
      · exact (measurable_of_countable fun m : Fin (r + 1) => m.val).comp
          (f := fun R : ℕ → ℕ → Fin (r + 1) => R 0 1) (by fun_prop) measurableSet_Ioi
  simp only [Fin.val_zero, Fin.val_one] at htsum
  rw [← hLHS_eq, htsum]
  refine integral_congr_ae ?_
  filter_upwards [ae_cascade_pos_and_tsum_lt_top hζ0 hζ1 hmono (HasLaw.id (μ := cascadeLaw(ζ)))]
    with u_c ⟨hpos, hlt⟩
  set w : (Fin r → ℕ) → ℝ≥0∞ := fun α => ∏ i, leafLabel u_c α i
  set W : ℝ≥0∞ := ∑' α : Fin r → ℕ, w α
  have hW0 : W ≠ 0 := fun h => hpos 0 (tsum_eq_zero_iff.1 h 0)
  have hWtop : W ≠ ∞ := hlt.ne
  let e2 : (Fin 2 → Fin r → ℕ) ≃ (Fin r → ℕ) × (Fin r → ℕ) :=
    finTwoArrowEquiv (Fin r → ℕ)
  have hnn : (∑' x : Fin k → ℕ, (∑' α : Fin r → ℕ, if Fin.take k hk α = x then w α else 0) ^ 2) /
      W ^ 2 =
      ∑' σ : Fin 2 → Fin r → ℕ,
        (w (σ 0) / W) * (w (σ 1) / W) *
          if k ≤ (Fin.prefixOverlap (σ 0) (σ 1)).val then (1 : ℝ≥0∞) else 0 := by
    have h1 : ∀ α β : Fin r → ℕ,
        (if k ≤ (Fin.prefixOverlap α β).val then (1 : ℝ≥0∞) else 0) =
        if Fin.take k hk α = Fin.take k hk β then 1 else 0 := fun α β => by
      simp [Fin.take_eq_take_iff_le_prefixOverlap hk α β]
    have hprod : ∑' σ : Fin 2 → Fin r → ℕ,
        (w (σ 0) / W) * (w (σ 1) / W) *
          (if k ≤ (Fin.prefixOverlap (σ 0) (σ 1)).val then (1 : ℝ≥0∞) else 0) =
        ∑' p : (Fin r → ℕ) × (Fin r → ℕ),
          (w p.1 / W) * (w p.2 / W) *
            (if Fin.take k hk p.1 = Fin.take k hk p.2 then (1 : ℝ≥0∞) else 0) := by
      rw [← e2.tsum_eq]
      refine tsum_congr fun σ => ?_
      simp [e2, h1]
    rw [hprod]
    have hsplit : ∑' x : Fin k → ℕ,
        (∑' α : Fin r → ℕ, if Fin.take k hk α = x then w α / W else 0) ^ 2 =
        (∑' x : Fin k → ℕ,
          (∑' α : Fin r → ℕ, if Fin.take k hk α = x then w α else 0) ^ 2) / W ^ 2 := by
      simp_rw [ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun x => ?_
      have hsq : (∑' α : Fin r → ℕ, if Fin.take k hk α = x then W⁻¹ * w α else 0) =
          W⁻¹ * ∑' α : Fin r → ℕ, if Fin.take k hk α = x then w α else 0 := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun α => by split_ifs <;> simp
      rw [hsq, mul_pow, ENNReal.inv_pow]
    rw [← hsplit]
    calc ∑' x : Fin k → ℕ, (∑' α : Fin r → ℕ, if Fin.take k hk α = x then w α / W else 0) ^ 2
        = ∑' x : Fin k → ℕ,
            (∑' α : Fin r → ℕ, if Fin.take k hk α = x then w α / W else 0) *
            (∑' β : Fin r → ℕ, if Fin.take k hk β = x then w β / W else 0) := by
          simp_rw [sq]
      _ = ∑' x : Fin k → ℕ, ∑' α : Fin r → ℕ, ∑' β : Fin r → ℕ,
            (if Fin.take k hk α = x then w α / W else 0) *
            (if Fin.take k hk β = x then w β / W else 0) := by
          refine tsum_congr fun x => ?_
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun α => ?_
          rw [← ENNReal.tsum_mul_left]
      _ = ∑' p : (Fin r → ℕ) × (Fin r → ℕ), ∑' x : Fin k → ℕ,
            (if Fin.take k hk p.1 = x then w p.1 / W else 0) *
            (if Fin.take k hk p.2 = x then w p.2 / W else 0) := by
          rw [tsum_prod', tsum_comm]
          refine tsum_congr fun α => ?_
          rw [tsum_comm]
      _ = ∑' p : (Fin r → ℕ) × (Fin r → ℕ),
            (w p.1 / W) * (w p.2 / W) *
              (if Fin.take k hk p.1 = Fin.take k hk p.2 then (1 : ℝ≥0∞) else 0) := by
          refine tsum_congr fun ⟨α, β⟩ => ?_
          rw [tsum_eq_single (Fin.take k hk α)]
          · by_cases h : Fin.take k hk α = Fin.take k hk β
            · simp [h]
            · have h' : Fin.take k hk β ≠ Fin.take k hk α := Ne.symm h
              simp [h, h']
          · intro x hx
            simp [Ne.symm hx]
  rw [hnn]
  have hsum_le : ∑' σ : Fin 2 → Fin r → ℕ,
      (w (σ 0) / W) * (w (σ 1) / W) *
        (if k ≤ (Fin.prefixOverlap (σ 0) (σ 1)).val then (1 : ℝ≥0∞) else 0) ≠ ∞ := by
    refine ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ∞) ?_
    calc ∑' σ : Fin 2 → Fin r → ℕ,
          (w (σ 0) / W) * (w (σ 1) / W) *
            (if k ≤ (Fin.prefixOverlap (σ 0) (σ 1)).val then (1 : ℝ≥0∞) else 0)
        ≤ ∑' σ : Fin 2 → Fin r → ℕ, (w (σ 0) / W) * (w (σ 1) / W) :=
          tsum_le_tsum (fun σ => by split_ifs <;> simp)
      _ = ∑' p : (Fin r → ℕ) × (Fin r → ℕ), (w p.1 / W) * (w p.2 / W) := by
          rw [← e2.tsum_eq]; rfl
      _ = (∑' α : Fin r → ℕ, w α / W) * (∑' β : Fin r → ℕ, w β / W) := by
          rw [tsum_prod']
          simp_rw [ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_mul_right]
      _ = 1 := by
          have h1 : ∑' α : Fin r → ℕ, w α / W = 1 := by
            simp_rw [ENNReal.div_eq_inv_mul]
            rw [ENNReal.tsum_mul_left]
            exact ENNReal.inv_mul_cancel hW0 hWtop
          rw [h1, mul_one]
  rw [ENNReal.tsum_toReal_eq (fun σ => ne_top_of_le_ne_top hsum_le (le_tsum _ σ))]
  refine tsum_congr fun σ => ?_
  rw [Fin.prod_univ_two, ENNReal.toReal_mul, ENNReal.toReal_mul]
  split_ifs <;> simp [w, W]

/-- Pure `ℝ≥0∞` block-sum identity: for any weights `a : (Fin r → ℕ) → ℝ≥0∞` with `A = ∑' α, a α`,
`(∑' x : Fin k → ℕ, (∑' α, if take k α = x then a α else 0)^2) / A^2` equals the two-replica sum
`∑' p, (a p.1 / A) * (a p.2 / A) * 1{k ≤ prefixOverlap p.1 p.2}`. -/
private theorem ennreal_block_sq_div_eq_tsum_overlap (a : (Fin r → ℕ) → ℝ≥0∞)
    (k : ℕ) (hk : k ≤ r) :
    (∑' x : Fin k → ℕ, (∑' α : Fin r → ℕ, if Fin.take k hk α = x then a α else 0) ^ 2) /
      (∑' α : Fin r → ℕ, a α) ^ 2 =
    ∑' p : (Fin r → ℕ) × (Fin r → ℕ),
      (a p.1 / ∑' α, a α) * (a p.2 / ∑' α, a α) *
        if k ≤ (Fin.prefixOverlap p.1 p.2).val then (1 : ℝ≥0∞) else 0 := by
  set A : ℝ≥0∞ := ∑' α : Fin r → ℕ, a α
  have hsplit : ∑' x : Fin k → ℕ,
      (∑' α : Fin r → ℕ, if Fin.take k hk α = x then a α / A else 0) ^ 2 =
      (∑' x : Fin k → ℕ,
        (∑' α : Fin r → ℕ, if Fin.take k hk α = x then a α else 0) ^ 2) / A ^ 2 := by
    simp_rw [ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    have hsq : (∑' α : Fin r → ℕ, if Fin.take k hk α = x then A⁻¹ * a α else 0) =
        A⁻¹ * ∑' α : Fin r → ℕ, if Fin.take k hk α = x then a α else 0 := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun α => by split_ifs <;> simp
    rw [hsq, mul_pow, ENNReal.inv_pow]
  rw [← hsplit]
  calc ∑' x : Fin k → ℕ, (∑' α : Fin r → ℕ, if Fin.take k hk α = x then a α / A else 0) ^ 2
      = ∑' x : Fin k → ℕ,
          (∑' α : Fin r → ℕ, if Fin.take k hk α = x then a α / A else 0) *
          (∑' β : Fin r → ℕ, if Fin.take k hk β = x then a β / A else 0) := by
        simp_rw [sq]
    _ = ∑' x : Fin k → ℕ, ∑' α : Fin r → ℕ, ∑' β : Fin r → ℕ,
          (if Fin.take k hk α = x then a α / A else 0) *
          (if Fin.take k hk β = x then a β / A else 0) := by
        refine tsum_congr fun x => ?_
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun α => ?_
        rw [← ENNReal.tsum_mul_left]
    _ = ∑' p : (Fin r → ℕ) × (Fin r → ℕ), ∑' x : Fin k → ℕ,
          (if Fin.take k hk p.1 = x then a p.1 / A else 0) *
          (if Fin.take k hk p.2 = x then a p.2 / A else 0) := by
        rw [tsum_prod', tsum_comm]
        refine tsum_congr fun α => ?_
        rw [tsum_comm]
    _ = ∑' p : (Fin r → ℕ) × (Fin r → ℕ),
          (a p.1 / A) * (a p.2 / A) *
            (if k ≤ (Fin.prefixOverlap p.1 p.2).val then (1 : ℝ≥0∞) else 0) := by
        refine tsum_congr fun ⟨α, β⟩ => ?_
        rw [tsum_eq_single (Fin.take k hk α)]
        · by_cases h : k ≤ (Fin.prefixOverlap α β).val
          · simp [h, (Fin.take_eq_take_iff_le_prefixOverlap hk α β).2 h]
          · have hne : Fin.take k hk β ≠ Fin.take k hk α := fun heq =>
              h ((Fin.take_eq_take_iff_le_prefixOverlap hk α β).1 heq.symm)
            simp [h, hne]
        · intro x hx
          simp [Ne.symm hx]

/-- Summing out a finite coordinate `s : S` in a nonnegative two-replica `tsum` over
`Fin 2 → S × A` when the test `φ : A → A → ℝ` depends only on `A`. -/
private theorem tsum_twoReplica_prod_eq {S A : Type*} [Fintype S]
    {a : S × A → ℝ} (ha_nn : ∀ x, 0 ≤ a x) (hsum_a : Summable a)
    {φ : A → A → ℝ} (hφ0 : ∀ x y, 0 ≤ φ x y) (hφ1 : ∀ x y, φ x y ≤ 1) :
    (∑' τ : Fin 2 → S × A, (∏ j : Fin 2, a (τ j)) * φ (τ 0).2 (τ 1).2) =
    ∑' p : A × A, (∑ s : S, a (s, p.1)) * (∑ s : S, a (s, p.2)) * φ p.1 p.2 := by
  let e2 : (Fin 2 → S × A) ≃ (S × S) × (A × A) :=
    (finTwoArrowEquiv _).trans
      ⟨fun ⟨x, y⟩ => ((x.1, y.1), (x.2, y.2)), fun ⟨⟨s1, s2⟩, ⟨a1, a2⟩⟩ => ((s1, a1), (s2, a2)),
       fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl⟩
  let esw : (S × S) × (A × A) ≃ (S × A) × (S × A) :=
    ⟨fun ⟨⟨s1, s2⟩, ⟨a1, a2⟩⟩ => ((s1, a1), (s2, a2)),
     fun ⟨x, y⟩ => ((x.1, y.1), (x.2, y.2)),
     fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl⟩
  have hsum_pair : Summable fun p : (S × S) × (A × A) =>
      a (p.1.1, p.2.1) * a (p.1.2, p.2.2) * φ p.2.1 p.2.2 := by
    have h1 := (hsum_a.mul_of_nonneg hsum_a ha_nn ha_nn).comp_injective esw.injective
    refine Summable.of_nonneg_of_le (fun p => mul_nonneg (mul_nonneg (ha_nn _) (ha_nn _)) (hφ0 _ _))
      (fun p => ?_) h1
    exact (mul_le_mul_of_nonneg_left (hφ1 _ _) (mul_nonneg (ha_nn _) (ha_nn _))).trans_eq (mul_one _)
  have hrew : (∑' τ : Fin 2 → S × A, (∏ j : Fin 2, a (τ j)) * φ (τ 0).2 (τ 1).2) =
      ∑' p : (S × S) × (A × A), a (p.1.1, p.2.1) * a (p.1.2, p.2.2) * φ p.2.1 p.2.2 := by
    rw [← e2.tsum_eq]
    exact tsum_congr fun τ => by rw [Fin.prod_univ_two]; rfl
  have hsum_s : ∀ s : S × S,
      Summable fun p : A × A => a (s.1, p.1) * a (s.2, p.2) * φ p.1 p.2 := fun s =>
    hsum_pair.comp_injective (Prod.mk_right_injective s)
  rw [hrew, hsum_pair.tsum_prod' hsum_s, tsum_fintype,
    ← Summable.tsum_finsetSum (fun s _ => hsum_s s)]
  refine tsum_congr fun ⟨α, β⟩ => ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [Fintype.sum_prod_type]
  calc ∑ σ₁ : S, ∑ σ₂ : S, a (σ₁, α) * a (σ₂, β)
      = ∑ σ₁ : S, a (σ₁, α) * ∑ σ₂ : S, a (σ₂, β) :=
        Finset.sum_congr rfl fun σ₁ _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ σ₁ : S, a (σ₁, α)) * (∑ σ₂ : S, a (σ₂, β)) := (Finset.sum_mul _ _ _).symm

/-- Summing out the finite spins `(σ₀, σ₁)` in the two-replica Gibbs tree-overlap average. -/
private theorem fullCascade_gibbs_overlap_ge_eq_pair_tsum
    {v : (Fin r → ℕ) → ℝ} (hv_pos : ∀ α, 0 < v α)
    {E : (Fin N → ℤˣ) × (Fin r → ℕ) → ℝ}
    (hsumE : Summable fun x : (Fin N → ℤˣ) × (Fin r → ℕ) => v x.2 * Real.exp (E x))
    (k : ℕ) :
    let Z := ∑' x : (Fin N → ℤˣ) × (Fin r → ℕ), v x.2 * Real.exp (E x)
    let S : (Fin r → ℕ) → ℝ := fun α => ∑ σ : Fin N → ℤˣ, Real.exp (E (σ, α))
    (∑' τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ),
      (∏ j : Fin 2, (v (τ j).2 * Real.exp (E (τ j))) / Z) *
      (if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0)) =
    ∑' p : (Fin r → ℕ) × (Fin r → ℕ),
      ((v p.1 * S p.1) / Z) * ((v p.2 * S p.2) / Z) *
      (if k ≤ (Fin.prefixOverlap p.1 p.2).val then (1 : ℝ) else 0) := by
  intro Z S
  have hZ_pos : 0 < Z := by
    have h0 : 0 < v (fun _ => 0) * Real.exp (E (fun _ => 1, fun _ => 0)) :=
      mul_pos (hv_pos _) (Real.exp_pos _)
    exact h0.trans_le (hsumE.le_tsum (fun _ => 1, fun _ => 0) fun _ _ =>
      mul_nonneg (hv_pos _).le (Real.exp_pos _).le)
  rw [tsum_twoReplica_prod_eq
    (a := fun x : (Fin N → ℤˣ) × (Fin r → ℕ) => v x.2 * Real.exp (E x) / Z)
    (fun x => div_nonneg (mul_nonneg (hv_pos _).le (Real.exp_pos _).le) hZ_pos.le)
    (hsumE.div_const Z)
    (φ := fun α β => if k ≤ (Fin.prefixOverlap α β).val then (1 : ℝ) else 0)
    (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)]
  refine tsum_congr fun ⟨α, β⟩ => ?_
  simp only [S, ← Finset.sum_div, ← Finset.mul_sum]

/-- Pure `ℝ≥0∞`-to-`ℝ` conversion of the two-replica overlap sum for positive weights `w` and `S`. -/
private theorem pair_tsum_overlap_eq_ennreal_ratio
    {w : (Fin r → ℕ) → ℝ≥0∞} (hw_pos : ∀ α, w α ≠ 0) (hw_lt : ∑' α, w α < ∞)
    {S : (Fin r → ℕ) → ℝ} (hS_pos : ∀ α, 0 < S α)
    (hsum : Summable fun α : Fin r → ℕ => (w α / ∑' β, w β).toReal * S α)
    (k : ℕ) (hk : k ≤ r) :
    let W := ∑' β : Fin r → ℕ, w β
    let Z := ∑' α : Fin r → ℕ, (w α / W).toReal * S α
    (∑' p : (Fin r → ℕ) × (Fin r → ℕ),
      (((w p.1 / W).toReal * S p.1) / Z) * (((w p.2 / W).toReal * S p.2) / Z) *
      (if k ≤ (Fin.prefixOverlap p.1 p.2).val then (1 : ℝ) else 0)) =
    ((∑' x : Fin k → ℕ,
        (∑' α : Fin r → ℕ, if Fin.take k hk α = x then w α * ENNReal.ofReal (S α) else 0) ^ 2) /
      (∑' α : Fin r → ℕ, w α * ENNReal.ofReal (S α)) ^ 2).toReal := by
  intro W Z
  have hW0 : W ≠ 0 := fun h => hw_pos 0 (tsum_eq_zero_iff.1 h 0)
  have hWtop : W ≠ ∞ := hw_lt.ne
  have hw_top : ∀ α, w α ≠ ∞ := fun α => ne_top_of_le_ne_top hWtop (le_tsum w α)
  have hv_pos : ∀ α, 0 < (w α / W).toReal := fun α =>
    ENNReal.toReal_pos (ENNReal.div_pos (hw_pos α) hWtop).ne' (ENNReal.div_lt_top (hw_top α) hW0).ne
  have hZ_pos : 0 < Z :=
    (mul_pos (hv_pos (fun _ => 0)) (hS_pos (fun _ => 0))).trans_le
      (hsum.le_tsum (fun _ => 0) fun _ _ => mul_nonneg (hv_pos _).le (hS_pos _).le)
  let a : (Fin r → ℕ) → ℝ≥0∞ := fun α => w α * ENNReal.ofReal (S α)
  let A : ℝ≥0∞ := ∑' α : Fin r → ℕ, a α
  have hA_eq : A = W * ENNReal.ofReal Z := by
    dsimp only [A, a, Z]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun α => mul_nonneg (hv_pos α).le (hS_pos α).le) hsum,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun α => ?_
    rw [ENNReal.ofReal_mul (hv_pos α).le,
      ENNReal.ofReal_toReal (ENNReal.div_lt_top (hw_top α) hW0).ne,
      ← mul_assoc, ENNReal.mul_div_cancel hW0 hWtop]
  have ha_div : ∀ α, (a α / A).toReal = ((w α / W).toReal * S α) / Z := fun α => by
    dsimp only [a]
    rw [hA_eq, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hW0) (Or.inl hWtop)]
    have hrew : W⁻¹ * (ENNReal.ofReal Z)⁻¹ * (w α * ENNReal.ofReal (S α)) =
        (w α / W) * (ENNReal.ofReal (S α) / ENNReal.ofReal Z) := by
      simp only [ENNReal.div_eq_inv_mul]; ring
    rw [hrew, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (hS_pos α).le, ENNReal.toReal_ofReal hZ_pos.le, mul_div_assoc]
  have htsum_eq : ((∑' x : Fin k → ℕ,
      (∑' α : Fin r → ℕ, if Fin.take k hk α = x then a α else 0) ^ 2) / A ^ 2).toReal =
      (∑' p : (Fin r → ℕ) × (Fin r → ℕ),
        (a p.1 / A) * (a p.2 / A) *
          if k ≤ (Fin.prefixOverlap p.1 p.2).val then (1 : ℝ≥0∞) else 0).toReal :=
    congrArg ENNReal.toReal (ennreal_block_sq_div_eq_tsum_overlap a k hk)
  have hterm_ne_top : ∀ p : (Fin r → ℕ) × (Fin r → ℕ),
      (a p.1 / A) * (a p.2 / A) *
        (if k ≤ (Fin.prefixOverlap p.1 p.2).val then (1 : ℝ≥0∞) else 0) ≠ ∞ := fun p => by
    have hle1 : ∀ α, a α / A ≤ 1 := fun α =>
      ENNReal.div_le_of_le_mul (by simpa only [one_mul] using le_tsum a α)
    have hp : (a p.1 / A) * (a p.2 / A) ≤ 1 := by
      simpa only [mul_one] using mul_le_mul (hle1 p.1) (hle1 p.2) zero_le zero_le
    have hif : (if k ≤ (Fin.prefixOverlap p.1 p.2).val then (1 : ℝ≥0∞) else 0) ≤ 1 := by
      split_ifs <;> simp
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      ((mul_le_mul hp hif zero_le zero_le).trans_eq (mul_one 1))
  have htoReal : (∑' p : (Fin r → ℕ) × (Fin r → ℕ),
        (a p.1 / A) * (a p.2 / A) *
          if k ≤ (Fin.prefixOverlap p.1 p.2).val then (1 : ℝ≥0∞) else 0).toReal =
      ∑' p : (Fin r → ℕ) × (Fin r → ℕ),
        (((w p.1 / W).toReal * S p.1) / Z) * (((w p.2 / W).toReal * S p.2) / Z) *
          if k ≤ (Fin.prefixOverlap p.1 p.2).val then (1 : ℝ) else 0 := by
    rw [ENNReal.tsum_toReal_eq hterm_ne_top]
    refine tsum_congr fun p => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ha_div p.1, ha_div p.2]
    split_ifs
    · rw [ENNReal.toReal_one]
    · rw [ENNReal.toReal_zero]
  exact Eq.trans htoReal.symm htsum_eq.symm

/-- Algebraic identity: for fixed cascade weights `v α > 0` with `∑' α, v α = 1` and leaf spin
weights `S α = ∑_σ exp(E(σ, α))` with `∑' α, v α * S α < ∞`, the two-replica Gibbs average of
`1{k ≤ prefixOverlap (τ 0).2 (τ 1).2}` equals the `ℝ≥0∞`-ratio. -/
private theorem tsum_prod_fin_exp_eq {v : (Fin r → ℕ) → ℝ}
    {E : (Fin N → ℤˣ) × (Fin r → ℕ) → ℝ}
    (hsumE : Summable fun x : (Fin N → ℤˣ) × (Fin r → ℕ) => v x.2 * Real.exp (E x)) :
    (∑' x : (Fin N → ℤˣ) × (Fin r → ℕ), v x.2 * Real.exp (E x)) =
      ∑' α : Fin r → ℕ, v α * ∑ σ : Fin N → ℤˣ, Real.exp (E (σ, α)) ∧
    Summable fun α : Fin r → ℕ => v α * ∑ σ : Fin N → ℤˣ, Real.exp (E (σ, α)) := by
  have hsum_σ : ∀ σ : Fin N → ℤˣ,
      Summable fun α : Fin r → ℕ => v α * Real.exp (E (σ, α)) := fun σ =>
    hsumE.comp_injective (Prod.mk_right_injective σ)
  constructor
  · have h1 := hsumE.tsum_prod' hsum_σ
    have h2 : (∑' σ : Fin N → ℤˣ, ∑' α : Fin r → ℕ, v α * Real.exp (E (σ, α))) =
        ∑' α : Fin r → ℕ, ∑ σ : Fin N → ℤˣ, v α * Real.exp (E (σ, α)) := by
      rw [tsum_fintype]
      exact (Summable.tsum_finsetSum (fun σ _ => hsum_σ σ)).symm
    exact h1.trans (h2.trans (tsum_congr fun α => (Finset.mul_sum _ _ _).symm))
  · have h := summable_sum (s := (Finset.univ : Finset (Fin N → ℤˣ)))
      (f := fun σ α => v α * Real.exp (E (σ, α))) (fun σ _ => hsum_σ σ)
    exact h.congr fun α => (Finset.mul_sum _ _ _).symm

private theorem fullCascade_gibbs_overlap_ge_eq_ennreal_ratio
    {w : (Fin r → ℕ) → ℝ≥0∞} (hpos : ∀ α : Fin r → ℕ, w α ≠ 0) (hlt : ∑' α : Fin r → ℕ, w α < ∞)
    {E : (Fin N → ℤˣ) × (Fin r → ℕ) → ℝ}
    (hsumE : Summable fun x : (Fin N → ℤˣ) × (Fin r → ℕ) =>
      (w x.2 / ∑' β, w β).toReal * Real.exp (E x))
    (k : ℕ) (hk : k ≤ r) :
    (∑' τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ),
      (∏ j : Fin 2,
        ((w (τ j).2 / ∑' β, w β).toReal * Real.exp (E (τ j))) /
          ∑' x, (w x.2 / ∑' β, w β).toReal * Real.exp (E x)) *
      (if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0)) =
    ((∑' x : Fin k → ℕ,
        (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
          w α * ENNReal.ofReal (∑ σ : Fin N → ℤˣ, Real.exp (E (σ, α)))
        else 0) ^ 2) /
      (∑' α : Fin r → ℕ,
        w α * ENNReal.ofReal (∑ σ : Fin N → ℤˣ, Real.exp (E (σ, α)))) ^ 2).toReal := by
  let v : (Fin r → ℕ) → ℝ := fun α => (w α / ∑' β, w β).toReal
  have hW0 : ∑' α : Fin r → ℕ, w α ≠ 0 := fun h => hpos 0 (tsum_eq_zero_iff.1 h 0)
  have hcw_pos : ∀ α, 0 < v α := fun α =>
    ENNReal.toReal_pos (ENNReal.div_pos (hpos α) hlt.ne).ne'
      (ENNReal.div_lt_top (ne_top_of_le_ne_top hlt.ne (le_tsum w α)) hW0).ne
  obtain ⟨hZ_eq, hsum_α⟩ := tsum_prod_fin_exp_eq (v := v) hsumE
  rw [fullCascade_gibbs_overlap_ge_eq_pair_tsum (v := v) hcw_pos hsumE k]
  rw [← pair_tsum_overlap_eq_ennreal_ratio (w := w) hpos hlt
    (S := fun α => ∑ σ : Fin N → ℤˣ, Real.exp (E (σ, α)))
    (fun _ => Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty) hsum_α k hk]
  exact tsum_congr fun p => by dsimp only [v]; rw [hZ_eq]

/-- Measurability of `fullRandomField` in `ω₁ : FullFieldDisorder r N × FullPerturbDisorder r N`. -/
private theorem measurable_fullRandomField (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (x : (Fin N → ℤˣ) × (Fin r → ℕ)) :
    Measurable fun ω₁ : FullFieldDisorder r N × FullPerturbDisorder r N =>
      fullRandomField h b u ω₁ x := by
  unfold fullRandomField fullHierarchicalField fullPerturbTerm
  refine (Measurable.add ?_ (Finset.measurable_sum _ fun q _ => ?_)).add ?_
  · simp only [dotProduct]
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul ((measurable_pi_apply i).comp
        ((measurable_pi_apply none).comp measurable_fst))
  · simp only [dotProduct]
    let kq : FullTreeIndex r := some ⟨q, Fin.take (q.val + 1) q.isLt x.2⟩
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul ((measurable_pi_apply i).comp
        ((measurable_pi_apply kq).comp measurable_fst))
  · refine Measurable.tsum fun m => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun a _ => measurable_const.mul ?_
    have hm0 : Measurable fun ω₁ : FullFieldDisorder r N × FullPerturbDisorder r N =>
        ω₁.2 m (a, none) :=
      (measurable_pi_apply (a, none)).comp ((measurable_pi_apply m).comp measurable_snd)
    have hmq : ∀ q : Fin r,
        Measurable fun ω₁ : FullFieldDisorder r N × FullPerturbDisorder r N =>
          ω₁.2 m (a, some ⟨q, Fin.take (q.val + 1) q.isLt x.2⟩) := fun q =>
      let kq : FullTreeIndex r := some ⟨q, Fin.take (q.val + 1) q.isLt x.2⟩
      (measurable_pi_apply (a, kq)).comp ((measurable_pi_apply m).comp measurable_snd)
    exact (measurable_const.mul hm0).add
      (Finset.measurable_sum _ fun q _ => measurable_const.mul (hmq q))

/-- Measurability of `fullLeafEnergy` in `(ω₁, g)`. -/
private theorem measurable_fullLeafEnergy {f : ℝ → ℝ} (hf : Measurable f)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (n : ℕ) (x : (Fin N → ℤˣ) × (Fin r → ℕ)) :
    Measurable fun ω : (FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → Fin N → ℝ) =>
      fullLeafEnergy f h b u n ω x := by
  unfold fullLeafEnergy
  refine (measurable_const.add ((measurable_fullRandomField h b u x).comp measurable_fst)).add ?_
  exact Finset.measurable_sum _ fun j _ =>
    hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
      ((measurable_pi_apply j).comp measurable_snd))

/-- Pointwise bound `0 ≤ ∑_τ (∏_j w(τ j) / Z) * 1{k ≤ overlap} ≤ 1` for any nonnegative
weights `w` on `(Fin N → ℤˣ) × (Fin r → ℕ)`. -/
private theorem abs_tsum_twoReplica_overlap_le_one
    (w : (Fin N → ℤˣ) × (Fin r → ℕ) → ℝ) (hw : ∀ x, 0 ≤ w x) (k : ℕ) :
    |∑' τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ),
        (∏ j : Fin 2, w (τ j) / ∑' x, w x) *
        (if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0)| ≤ 1 := by
  set Z := ∑' x, w x
  have hZ_nn : 0 ≤ Z := tsum_nonneg hw
  by_cases hsum : Summable w
  · by_cases hZ0 : Z = 0
    · have h0 : ∀ τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ),
          (∏ j : Fin 2, w (τ j) / Z) *
            (if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0) = 0 := fun τ => by
        rw [hZ0, Fin.prod_univ_two]; simp
      simp only [h0, tsum_zero, abs_zero, zero_le_one]
    · have hZ_pos : 0 < Z := lt_of_le_of_ne hZ_nn (Ne.symm hZ0)
      have hsum2 : Summable fun τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ) =>
          (w (τ 0) / Z) * (w (τ 1) / Z) := by
        have h := (hsum.div_const Z).mul_of_nonneg (hsum.div_const Z)
          (fun x => div_nonneg (hw x) hZ_pos.le) (fun x => div_nonneg (hw x) hZ_pos.le)
        exact h.comp_injective (finTwoArrowEquiv _).injective
      have hle_pt : ∀ τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ),
          (∏ j : Fin 2, w (τ j) / Z) *
            (if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0) ≤
          (w (τ 0) / Z) * (w (τ 1) / Z) := fun τ => by
        rw [Fin.prod_univ_two]
        have hnn : 0 ≤ (w (τ 0) / Z) * (w (τ 1) / Z) :=
          mul_nonneg (div_nonneg (hw _) hZ_pos.le) (div_nonneg (hw _) hZ_pos.le)
        split_ifs
        · rw [mul_one]
        · rw [mul_zero]; exact hnn
      have hnn_pt : ∀ τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ),
          0 ≤ (∏ j : Fin 2, w (τ j) / Z) *
            (if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0) := fun τ => by
        rw [Fin.prod_univ_two]
        exact mul_nonneg (mul_nonneg (div_nonneg (hw _) hZ_pos.le) (div_nonneg (hw _) hZ_pos.le))
          (by split_ifs <;> norm_num)
      rw [abs_of_nonneg (tsum_nonneg hnn_pt)]
      have hle := Summable.tsum_le_tsum hle_pt (Summable.of_nonneg_of_le hnn_pt hle_pt hsum2) hsum2
      refine hle.trans_eq ?_
      have h1 : ∑' τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ), (w (τ 0) / Z) * (w (τ 1) / Z) =
          (∑' x, w x / Z) * (∑' y, w y / Z) := by
        have he2 : ∑' τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ), (w (τ 0) / Z) * (w (τ 1) / Z) =
            ∑' p : ((Fin N → ℤˣ) × (Fin r → ℕ)) × ((Fin N → ℤˣ) × (Fin r → ℕ)),
              (w p.1 / Z) * (w p.2 / Z) :=
          (finTwoArrowEquiv ((Fin N → ℤˣ) × (Fin r → ℕ))).tsum_eq
            (fun p : ((Fin N → ℤˣ) × (Fin r → ℕ)) × ((Fin N → ℤˣ) × (Fin r → ℕ)) =>
              (w p.1 / Z) * (w p.2 / Z))
        rw [he2]
        exact ((hsum.div_const Z).tsum_mul_tsum (hsum.div_const Z)
          ((hsum.div_const Z).mul_of_nonneg (hsum.div_const Z)
            (fun x => div_nonneg (hw x) hZ_pos.le) (fun x => div_nonneg (hw x) hZ_pos.le))).symm
      rw [h1, tsum_div_const, div_self hZ0, one_mul]
  · have hZ0 : Z = 0 := tsum_eq_zero_of_not_summable hsum
    have h0 : ∀ τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ),
        (∏ j : Fin 2, w (τ j) / Z) *
          (if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0) = 0 := fun τ => by
      rw [hZ0, Fin.prod_univ_two]; simp
    simp only [h0, tsum_zero, abs_zero, zero_le_one]

/-- Pure `ℝ≥0∞` bound: `(∑' x, (∑' α, if take k α = x then a α else 0)^2) / (∑' α, a α)^2 ≤ 1`. -/
private theorem ennreal_block_sq_div_le_one (a : (Fin r → ℕ) → ℝ≥0∞) (k : ℕ) (hk : k ≤ r) :
    ((∑' x : Fin k → ℕ, (∑' α : Fin r → ℕ, if Fin.take k hk α = x then a α else 0) ^ 2) /
      (∑' α : Fin r → ℕ, a α) ^ 2).toReal ≤ 1 := by
  have hnum : (∑' x : Fin k → ℕ,
      (∑' α : Fin r → ℕ, if Fin.take k hk α = x then a α else 0) ^ 2) ≤
      (∑' α : Fin r → ℕ, a α) ^ 2 := by
    let b : (Fin k → ℕ) → ℝ≥0∞ := fun x => ∑' α : Fin r → ℕ, if Fin.take k hk α = x then a α else 0
    have hsum_b : ∑' x : Fin k → ℕ, b x = ∑' α : Fin r → ℕ, a α := by
      dsimp [b]
      rw [tsum_comm]
      refine tsum_congr fun α => ?_
      rw [tsum_eq_single (Fin.take k hk α)]
      · simp
      · intro x hx; simp [Ne.symm hx]
    rw [← hsum_b]
    calc ∑' x : Fin k → ℕ, b x ^ 2
        = ∑' x : Fin k → ℕ, b x * b x := by simp_rw [sq]
      _ ≤ ∑' x : Fin k → ℕ, b x * ∑' y : Fin k → ℕ, b y :=
          tsum_le_tsum fun x => mul_le_mul_right (le_tsum b x) (b x)
      _ = (∑' x : Fin k → ℕ, b x) ^ 2 := by rw [ENNReal.tsum_mul_right, sq]
  have hdiv : ((∑' x : Fin k → ℕ, (∑' α : Fin r → ℕ, if Fin.take k hk α = x then a α else 0) ^ 2) /
      (∑' α : Fin r → ℕ, a α) ^ 2) ≤ 1 :=
    ENNReal.div_le_of_le_mul (by simpa only [one_mul] using hnum)
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa only [ENNReal.ofReal_one] using hdiv)

/-- Almost-sure summability of `x ↦ cascadeWeight(u_c; x.2) * exp(fullLeafEnergy ... x)` for
fixed `u_c`, `n`, `g`. -/
private theorem ae_summable_cascadeWeight_mul_exp_fullLeafEnergy (hN : N ≠ 0)
    {f : ℝ → ℝ} {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {u_c : (Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞}
    (hcw_pos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (hcw_sum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u_c; α)) 1)
    (n : ℕ) (g : ℕ → Fin N → ℝ) :
    ∀ᵐ ω₁ ∂((fullFieldLaw[r, N]).prod (fullPerturbLaw[r, N])),
      Summable fun x : (Fin N → ℤˣ) × (Fin r → ℕ) =>
        cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f h b u n (ω₁, g) x) := by
  let P1 := (fullFieldLaw[r, N]).prod (fullPerturbLaw[r, N])
  have hpat_le : ∀ σ : Fin N → ℤˣ,
      ∑ j ∈ Finset.range n,
        f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ⬝ᵥ g j) ≤ n * (C : ℝ) :=
    fun σ => (Finset.sum_le_sum fun j _ => (le_abs_self _).trans (hC _)).trans (by simp)
  set V := N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2
  let shift : ℝ := -Real.log (2 ^ N) - N * h (Fin.last r) / 2
  have hG := fun x => hasGaussianLaw_fullRandomField (r := r) hN h0 hm hb hb0 hu x
  have hint_x : ∀ x : (Fin N → ℤˣ) × (Fin r → ℕ),
      Integrable (fun ω₁ => cascadeWeight(r, u_c; x.2) *
        Real.exp (fullLeafEnergy f h b u n (ω₁, g) x)) P1 := fun x => by
    have h1 : Integrable (fun ω₁ => Real.exp (fullRandomField h b u ω₁ x)) P1 := by
      simpa using integrable_exp_mul_of_hasGaussianLaw (hG x).1 1
    have hmeas_E : Measurable fun ω₁ : FullFieldDisorder r N × FullPerturbDisorder r N =>
        fullLeafEnergy f h b u n (ω₁, g) x := by
      simp only [fullLeafEnergy]
      exact (measurable_const.add (measurable_fullRandomField h b u x)).add measurable_const
    refine (h1.const_mul (cascadeWeight(r, u_c; x.2) * Real.exp (shift + n * (C : ℝ)))).mono'
      (measurable_const.mul (Real.measurable_exp.comp hmeas_E)).aestronglyMeasurable
      (ae_of_all _ fun ω₁ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hcw_pos _).le (Real.exp_pos _).le), mul_assoc,
      ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hcw_pos _).le
    simp only [fullLeafEnergy, shift]; linarith [hpat_le x.1]
  have hsumm_int : Summable fun x : (Fin N → ℤˣ) × (Fin r → ℕ) =>
      ∫ ω₁, cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f h b u n (ω₁, g) x) ∂P1 := by
    let B : ℝ := Real.exp (shift + n * (C : ℝ)) * Real.exp (√V + V / 2)
    have hsumm_prod : Summable fun x : (Fin N → ℤˣ) × (Fin r → ℕ) =>
        cascadeWeight(r, u_c; x.2) * B := by
      rw [summable_prod_of_nonneg (fun _ => mul_nonneg (hcw_pos _).le (by positivity))]
      exact ⟨fun _ => hcw_sum.summable.mul_right B, hasSum_fintype _ |>.summable⟩
    refine .of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => mul_nonneg (hcw_pos _).le (Real.exp_pos _).le)
      (fun x => ?_) hsumm_prod
    have h1 : Integrable (fun ω₁ => Real.exp (fullRandomField h b u ω₁ x)) P1 := by
      simpa using integrable_exp_mul_of_hasGaussianLaw (hG x).1 1
    calc ∫ ω₁, cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f h b u n (ω₁, g) x) ∂P1
        ≤ ∫ ω₁, cascadeWeight(r, u_c; x.2) * Real.exp (shift + n * (C : ℝ)) *
            Real.exp (fullRandomField h b u ω₁ x) ∂P1 := by
          refine integral_mono (hint_x x) (h1.const_mul _) fun ω₁ => ?_
          rw [mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hcw_pos _).le
          simp only [fullLeafEnergy, shift]; linarith [hpat_le x.1]
      _ = cascadeWeight(r, u_c; x.2) * Real.exp (shift + n * (C : ℝ)) *
            ∫ ω₁, Real.exp (fullRandomField h b u ω₁ x) ∂P1 := integral_const_mul _ _
      _ ≤ cascadeWeight(r, u_c; x.2) * B := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((hG x).1.integral_exp_le (hG x).2.2) (Real.exp_pos _).le) (hcw_pos _).le
  have hlint : ∫⁻ ω₁, ∑' x : (Fin N → ℤˣ) × (Fin r → ℕ),
      ENNReal.ofReal (cascadeWeight(r, u_c; x.2) *
        Real.exp (fullLeafEnergy f h b u n (ω₁, g) x)) ∂P1 < ∞ := by
    rw [lintegral_tsum fun x => (hint_x x).aemeasurable.ennreal_ofReal]
    have hrew : ∀ x : (Fin N → ℤˣ) × (Fin r → ℕ),
        (∫⁻ ω₁, ENNReal.ofReal (cascadeWeight(r, u_c; x.2) *
          Real.exp (fullLeafEnergy f h b u n (ω₁, g) x)) ∂P1) =
        ENNReal.ofReal (∫ ω₁, cascadeWeight(r, u_c; x.2) *
          Real.exp (fullLeafEnergy f h b u n (ω₁, g) x) ∂P1) := fun x =>
      (ofReal_integral_eq_lintegral_ofReal (hint_x x)
        (ae_of_all _ fun _ => mul_nonneg (hcw_pos _).le (Real.exp_pos _).le)).symm
    simp_rw [hrew, ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ => integral_nonneg fun _ => mul_nonneg (hcw_pos _).le (Real.exp_pos _).le)
      hsumm_int]
    exact ENNReal.ofReal_lt_top
  refine (ae_lt_top' (AEMeasurable.tsum fun x => (hint_x x).aemeasurable.ennreal_ofReal)
    hlint.ne).mono fun ω₁ hlt => ?_
  have hsum_nn : Summable fun x : (Fin N → ℤˣ) × (Fin r → ℕ) =>
      (ENNReal.ofReal (cascadeWeight(r, u_c; x.2) *
        Real.exp (fullLeafEnergy f h b u n (ω₁, g) x))).toReal :=
    ENNReal.summable_toReal hlt.ne
  refine hsum_nn.congr fun x => ENNReal.toReal_ofReal (mul_nonneg (hcw_pos _).le (Real.exp_pos _).le)

/-- For every fixed `n : ℕ` and `g : ℕ → Fin N → ℝ`, the cascade-and-disorder average of the
full-cascade tree-overlap indicator `1{k ≤ prefixOverlap}` equals `1` if `k = 0` and
`1 - ζ (k - 1)` if `k ≥ 1`. -/
private theorem fullCascade_treeOverlap_ge_eq_fixed (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : ℝ → ℝ} {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (n : ℕ) (g : ℕ → Fin N → ℝ) (k : ℕ) (hk : k ≤ r) :
    let PF := fullFieldLaw[r, N]
    let PJ := fullPerturbLaw[r, N]
    (∫ u_c, ∫ ω₁ : FullFieldDisorder r N × FullPerturbDisorder r N,
        ∑' τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ),
          (∏ j : Fin 2,
            (cascadeWeight(r, u_c; (τ j).2) * Real.exp (fullLeafEnergy f h b u n (ω₁, g) (τ j))) /
              ∑' x, cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f h b u n (ω₁, g) x)) *
          (if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0)
      ∂(PF.prod PJ) ∂cascadeLaw(ζ)) =
      if k = 0 then 1 else 1 - ζ (k - 1) := by
  intro PF PJ
  let μ_casc : Measure (((Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞) ×
      ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N)) :=
    cascadeLaw(ζ).prod labelLaw(fun _ => vertexMarkLaw N)
  let R : VertexMark N →
      (((Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞) ×
        ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N)) → ℝ :=
    fun η₀ ⟨u_c, η⟩ =>
      ((∑' x : Fin k → ℕ,
          (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
            (∏ i, leafLabel u_c α i) * leafSpinPartition f h b u n η₀ g (leafLabel η α)
          else 0) ^ 2) /
        (∑' α : Fin r → ℕ,
          (∏ i, leafLabel u_c α i) * leafSpinPartition f h b u n η₀ g (leafLabel η α)) ^ 2).toReal
  have hmeas_spin : ∀ α : Fin r → ℕ,
      Measurable fun p : VertexMark N × ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N) =>
        leafSpinPartition f h b u n p.1 g (leafLabel p.2 α) := fun α => by
    unfold leafSpinPartition pathRandomField
    refine ENNReal.measurable_ofReal.comp
      (Finset.measurable_sum _ fun σ _ => Real.measurable_exp.comp ?_)
    refine (measurable_const.add ?_).add measurable_const
    refine Measurable.add (Measurable.add ?_ (Finset.measurable_sum _ fun q _ => ?_)) ?_
    · simp only [dotProduct]
      exact Finset.measurable_sum _ fun i _ =>
        measurable_const.mul ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
    · simp only [dotProduct, leafLabel_def]
      exact Finset.measurable_sum _ fun i _ =>
        measurable_const.mul ((measurable_pi_apply i).comp
          (measurable_fst.comp ((measurable_pi_apply (α q)).comp
            ((measurable_pi_apply (⟨q.val, Fin.take q.val q.isLt.le α⟩ : Σ l : ℕ, Fin l → ℕ)).comp
              measurable_snd))))
    · refine Measurable.tsum fun m => measurable_const.mul ?_
      refine Finset.measurable_sum _ fun a _ => measurable_const.mul ?_
      have h1 : Measurable fun p : VertexMark N × ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N) =>
          p.1.2 m a :=
        (measurable_pi_apply a).comp ((measurable_pi_apply m).comp
          (measurable_snd.comp measurable_fst))
      have h2 : ∀ q : Fin r,
          Measurable fun p : VertexMark N × ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N) =>
            (leafLabel p.2 α q).2 m a := fun q => by
        simp only [leafLabel_def]
        exact (measurable_pi_apply a).comp ((measurable_pi_apply m).comp
          (measurable_snd.comp ((measurable_pi_apply (α q)).comp
            ((measurable_pi_apply (⟨q.val, Fin.take q.val q.isLt.le α⟩ : Σ l : ℕ, Fin l → ℕ)).comp
              measurable_snd))))
      exact (measurable_const.mul h1).add
        (Finset.measurable_sum _ fun q _ => measurable_const.mul (h2 q))
  have hmeas_R : Measurable fun q : ((Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞) ×
      (VertexMark N × ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N)) =>
      R q.2.1 (q.1, q.2.2) := by
    refine ENNReal.measurable_toReal.comp (Measurable.div ?_ ?_)
    · refine Measurable.tsum fun x => (Measurable.tsum fun α => ?_).pow_const 2
      by_cases hx : Fin.take k hk α = x
      · simp only [hx, ↓reduceIte]
        exact (Finset.measurable_prod _ fun i _ =>
          ((measurable_pi_apply (α i)).comp
            ((measurable_pi_apply (⟨i.val, Fin.take i.val i.isLt.le α⟩ : Σ l : ℕ, Fin l → ℕ)).comp
              measurable_fst))).mul ((hmeas_spin α).comp measurable_snd)
      · simp only [hx, ↓reduceIte]; exact measurable_const
    · refine (Measurable.tsum fun α => ?_).pow_const 2
      exact (Finset.measurable_prod _ fun i _ =>
        ((measurable_pi_apply (α i)).comp
          ((measurable_pi_apply (⟨i.val, Fin.take i.val i.isLt.le α⟩ : Σ l : ℕ, Fin l → ℕ)).comp
            measurable_fst))).mul ((hmeas_spin α).comp measurable_snd)
  have hR_le : ∀ η₀ z, |R η₀ z| ≤ 1 := fun η₀ ⟨u_c, η⟩ => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ennreal_block_sq_div_le_one
      (fun α => (∏ i, leafLabel u_c α i) * leafSpinPartition f h b u n η₀ g (leafLabel η α)) k hk
  have hmp := measurePreserving_assembleFullDisorder r N
  have hstep_uc : ∀ᵐ u_c ∂cascadeLaw(ζ),
      (∫ ω₁ : FullFieldDisorder r N × FullPerturbDisorder r N,
        ∑' τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ),
          (∏ j : Fin 2,
            (cascadeWeight(r, u_c; (τ j).2) * Real.exp (fullLeafEnergy f h b u n (ω₁, g) (τ j))) /
              ∑' x, cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f h b u n (ω₁, g) x)) *
          (if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0)
        ∂(PF.prod PJ)) =
      ∫ p : VertexMark N × ((Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N), R p.1 (u_c, p.2)
        ∂((vertexMarkLaw N).prod labelLaw(fun _ => vertexMarkLaw N)) := by
    filter_upwards [ae_cascade_pos_and_tsum_lt_top hζ0 hζ1 hmono (HasLaw.id (μ := cascadeLaw(ζ))),
      ae_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono (HasLaw.id (μ := cascadeLaw(ζ)))]
      with u_c ⟨hpos_u, hlt_u⟩ ⟨hcw_pos, hcw_sum⟩
    dsimp only [id_eq] at hpos_u hlt_u hcw_pos hcw_sum
    have hsum_ae := ae_summable_cascadeWeight_mul_exp_fullLeafEnergy hN hC h0 hm hb hb0 hu
      hcw_pos hcw_sum n g
    have hpt_ae : ∀ᵐ p ∂((vertexMarkLaw N).prod labelLaw(fun _ => vertexMarkLaw N)),
        (∑' τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ),
          (∏ j : Fin 2,
            (cascadeWeight(r, u_c; (τ j).2) *
              Real.exp (fullLeafEnergy f h b u n (assembleFullDisorder r N p, g) (τ j))) /
              ∑' x, cascadeWeight(r, u_c; x.2) *
                Real.exp (fullLeafEnergy f h b u n (assembleFullDisorder r N p, g) x)) *
          (if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0)) =
        R p.1 (u_c, p.2) := by
      filter_upwards [hmp.quasiMeasurePreserving.ae hsum_ae] with ⟨η₀, η⟩ hsum_p
      rw [fullCascade_gibbs_overlap_ge_eq_ennreal_ratio hpos_u hlt_u hsum_p k hk]
      simp only [R, leafSpinPartition, fullLeafEnergy, fullRandomField_assembleFullDisorder]
    have hmeas_E : ∀ x : (Fin N → ℤˣ) × (Fin r → ℕ),
        Measurable fun ω₁ : FullFieldDisorder r N × FullPerturbDisorder r N =>
          fullLeafEnergy f h b u n (ω₁, g) x := fun x => by
      simp only [fullLeafEnergy]
      exact (measurable_const.add (measurable_fullRandomField h b u x)).add measurable_const
    have hR_aem : AEStronglyMeasurable
        (fun ω₁ : FullFieldDisorder r N × FullPerturbDisorder r N =>
          ∑' τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ),
            (∏ j : Fin 2,
              (cascadeWeight(r, u_c; (τ j).2) * Real.exp (fullLeafEnergy f h b u n (ω₁, g) (τ j))) /
                ∑' x, cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f h b u n (ω₁, g) x)) *
            (if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0))
        (PF.prod PJ) :=
      (Measurable.tsum fun τ =>
        ((Finset.measurable_prod _ fun j _ =>
          (measurable_const.mul (Real.measurable_exp.comp (hmeas_E (τ j)))).div
            (Measurable.tsum fun x =>
              measurable_const.mul (Real.measurable_exp.comp (hmeas_E x)))).mul
          measurable_const)).aestronglyMeasurable
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])]
    exact integral_congr_ae hpt_ae
  rw [integral_congr_ae hstep_uc]
  have hfubini : ∀ {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
      (μA : Measure A) (μB : Measure B) (μC : Measure C)
      [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] [IsProbabilityMeasure μC]
      (G : A → B → C → ℝ) (hGm : Measurable fun q : A × (B × C) => G q.1 q.2.1 q.2.2)
      (hGb : ∀ a b c, |G a b c| ≤ 1),
      (∫ a, ∫ p : B × C, G a p.1 p.2 ∂(μB.prod μC) ∂μA) =
      ∫ b, ∫ z : A × C, G z.1 b z.2 ∂(μA.prod μC) ∂μB := by
    intro A B C _ _ _ μA μB μC _ _ _ G hGm hGb
    have h1 : ∀ a, ∫ p : B × C, G a p.1 p.2 ∂(μB.prod μC) = ∫ b, ∫ c, G a b c ∂μC ∂μB := fun a =>
      integral_prod (fun p : B × C => G a p.1 p.2)
        (Integrable.of_bound ((hGm.comp (measurable_const (a := a).prodMk measurable_id)).aestronglyMeasurable)
          1 (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hGb _ _ _))
    refine (integral_congr_ae (ae_of_all _ h1)).trans ?_
    have hm_ab : Measurable fun p : (A × B) × C => G p.1.1 p.1.2 p.2 :=
      hGm.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hint_ab : Integrable (fun p : A × B => ∫ c, G p.1 p.2 c ∂μC) (μA.prod μB) := by
      refine Integrable.of_bound hm_ab.stronglyMeasurable.integral_prod_right.aestronglyMeasurable 1
        (ae_of_all _ fun p => ?_)
      have hle := norm_integral_le_of_norm_le_const (μ := μC) (f := fun c => G p.1 p.2 c) (C := 1)
        (ae_of_all _ fun c => by rw [Real.norm_eq_abs]; exact hGb _ _ _)
      rwa [probReal_univ, one_mul] at hle
    rw [integral_integral_swap hint_ab]
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    exact (integral_prod (fun z : A × C => G z.1 b z.2)
      (Integrable.of_bound
        ((hGm.comp (measurable_fst.prodMk (measurable_const (a := b).prodMk measurable_snd))).aestronglyMeasurable)
        1 (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hGb _ _ _))).symm
  rw [hfubini cascadeLaw(ζ) (vertexMarkLaw N) labelLaw(fun _ => vertexMarkLaw N)
    (fun u_c η₀ η => R η₀ (u_c, η)) hmeas_R (fun u_c η₀ η => hR_le η₀ (u_c, η))]
  have hinner : ∀ᵐ η₀ ∂vertexMarkLaw N,
      ∫ z, R η₀ z ∂μ_casc = if k = 0 then 1 else 1 - ζ (k - 1) := by
    filter_upwards [ae_lintegral_leafSpinPartition_lt_top hN hC h0 hm hb hb0 hu n g] with η₀ hfin
    let Y := parisiRecursionENNReal ζ (fun _ => vertexMarkLaw N) (leafSpinPartition f h b u n η₀ g)
    have hYr : Measurable (Y r) := by
      have heq : Y r = leafSpinPartition f h b u n η₀ g :=
        funext (parisiRecursionENNReal_self _ _ _)
      rw [heq]
      exact measurable_leafSpinPartition f h b u n η₀ g
    have hYrec : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun _ : Fin l => vertexMarkLaw N,
        Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂vertexMarkLaw N) ^ (ζ l)⁻¹ :=
      fun l hl => ae_of_all _ fun θ => parisiRecursionENNReal_lt _ _ _ hl θ
    have ⟨hY0_pos, hY0_top⟩ := parisiRecursionENNReal_pos_and_lt_top
      (τ := fun _ => vertexMarkLaw N) hζ0
      (fun p hp => (hζ1 p hp).le) (measurable_leafSpinPartition f h b u n η₀ g)
      (leafSpinPartition_pos f h b u n η₀ g) hfin
    have htilted := integral_tilted_cascade_overlap_ge (r := r) hζ0 hζ1 hmono hYr hYrec
      hY0_pos.ne' hY0_top.ne (HasLaw.id (μ := μ_casc)) k hk
    have hsimp_Yr : ∀ (η : (Σ l : ℕ, Fin l → ℕ) → ℕ → VertexMark N) (α : Fin r → ℕ),
        Y r (leafLabel η α) = leafSpinPartition f h b u n η₀ g (leafLabel η α) := fun η α =>
      parisiRecursionENNReal_self _ _ _ _
    simp only [hsimp_Yr] at htilted
    have hR_eq : ∫ z, R η₀ z ∂μ_casc =
        ∫ u_c, ((∑' x : Fin k → ℕ,
            (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
              ∏ i, leafLabel u_c α i else 0) ^ 2) /
          (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i) ^ 2).toReal ∂cascadeLaw(ζ) := by
      refine htilted.trans ?_
      have h1 := integral_fun_fst (μ := cascadeLaw(ζ)) (ν := labelLaw(fun _ => vertexMarkLaw N))
        (f := fun u_c : (Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞ =>
          ((∑' x : Fin k → ℕ,
              (∑' α : Fin r → ℕ, if Fin.take k hk α = x then ∏ i, leafLabel u_c α i else 0) ^ 2) /
            (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i) ^ 2).toReal)
      rw [probReal_univ, one_smul] at h1
      exact h1
    rw [hR_eq, integral_cascade_block_sq_div_eq hζ0 hζ1 hmono k hk]
  rw [integral_congr_ae hinner, integral_const, probReal_univ, one_smul]

/-- **Tree-overlap law of the full-cascade enriched model** (OpenAI 2026, Eq. (5.5)):
for every `N ≠ 0`, `t`, monotone `h` with `0 ≤ h 0`, summable `b ≥ 0`, bounded `|u| ≤ K`,
and `k ≤ r`, the expected full-cascade Gibbs probability that two independent replicas have tree
overlap at least `k` equals `1` if `k = 0` and `1 - ζ (k - 1)` if `k ≥ 1`. -/
theorem fullCascade_treeOverlap_ge_eq (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (t : ℝ) (k : ℕ) (hk : k ≤ r) :
    let PF := fullFieldLaw[r, N]
    let PJ := fullPerturbLaw[r, N]
    let PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
    let P := (PF.prod PJ).prod PX
    (∫ u_c, ∫ n : ℕ, ∫ ω, ∑' τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ),
        (∏ j : Fin 2,
          (cascadeWeight(r, u_c; (τ j).2) * Real.exp (fullLeafEnergy f h b u n ω (τ j))) /
            ∑' x, cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f h b u n ω x)) *
        (if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0)
      ∂P ∂poissonMeasure (N * t).toNNReal ∂cascadeLaw(ζ)) =
      if k = 0 then 1 else 1 - ζ (k - 1) := by
  intro PF PJ PX P
  let F : ((Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞) → ℕ →
      (FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → Fin N → ℝ) → ℝ :=
    fun u_c n ω =>
      ∑' τ : Fin 2 → (Fin N → ℤˣ) × (Fin r → ℕ),
        (∏ j : Fin 2,
          (cascadeWeight(r, u_c; (τ j).2) * Real.exp (fullLeafEnergy f h b u n ω (τ j))) /
            ∑' x, cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f h b u n ω x)) *
        (if k ≤ (Fin.prefixOverlap (τ 0).2 (τ 1).2).val then (1 : ℝ) else 0)
  have hmeas_F : ∀ n : ℕ, Measurable fun p : (((Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞) ×
      ((FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → Fin N → ℝ))) =>
      F p.1 n p.2 := fun n => by
    refine Measurable.tsum fun τ => (Finset.measurable_prod _ fun j _ => ?_).mul measurable_const
    have hcw : ∀ α : Fin r → ℕ,
        Measurable fun u_c : (Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞ => cascadeWeight(r, u_c; α) :=
      fun α => ENNReal.measurable_toReal.comp ((Finset.measurable_prod _ fun i _ =>
        (measurable_pi_apply (α i)).comp
          (measurable_pi_apply (⟨i.val, Fin.take i.val i.isLt.le α⟩ : Σ l : ℕ, Fin l → ℕ))).div
        (Measurable.tsum fun β => Finset.measurable_prod _ fun i _ =>
          (measurable_pi_apply (β i)).comp
            (measurable_pi_apply (⟨i.val, Fin.take i.val i.isLt.le β⟩ : Σ l : ℕ, Fin l → ℕ))))
    exact (((hcw (τ j).2).comp measurable_fst).mul
      (Real.measurable_exp.comp ((measurable_fullLeafEnergy hf h b u n (τ j)).comp
        measurable_snd))).div
      (Measurable.tsum fun x =>
        ((hcw x.2).comp measurable_fst).mul
          (Real.measurable_exp.comp ((measurable_fullLeafEnergy hf h b u n x).comp measurable_snd)))
  have hF_bound : ∀ u_c n ω, |F u_c n ω| ≤ 1 := fun u_c n ω =>
    abs_tsum_twoReplica_overlap_le_one
      (fun x => cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f h b u n ω x))
      (fun x => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) k
  have hint_un : Integrable (fun p : ((Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞) × ℕ =>
      ∫ ω, F p.1 p.2 ω ∂P) (cascadeLaw(ζ).prod (poissonMeasure (N * t).toNNReal)) := by
    have hm : Measurable fun p : ((Σ l : ℕ, Fin l → ℕ) → ℕ → ℝ≥0∞) × ℕ => ∫ ω, F p.1 p.2 ω ∂P :=
      measurable_from_prod_countable_left fun n =>
        (hmeas_F n).stronglyMeasurable.integral_prod_right.measurable
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    have := norm_integral_le_of_norm_le_const (μ := P) (f := F p.1 p.2) (C := 1)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hF_bound _ _ _)
    simpa [probReal_univ] using this
  change (∫ u_c, ∫ n : ℕ, ∫ ω, F u_c n ω ∂P ∂poissonMeasure (N * t).toNNReal ∂cascadeLaw(ζ)) = _
  rw [integral_integral_swap hint_un]
  have hfubini2 : ∀ {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
      (μA : Measure A) (μB : Measure B) (μC : Measure C)
      [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] [IsProbabilityMeasure μC]
      (G : A → B × C → ℝ) (hGm : Measurable fun q : A × (B × C) => G q.1 q.2)
      (hGb : ∀ a bc, |G a bc| ≤ 1),
      (∫ a, ∫ bc : B × C, G a bc ∂(μB.prod μC) ∂μA) =
      ∫ c, ∫ a, ∫ b, G a (b, c) ∂μB ∂μA ∂μC := by
    intro A B C _ _ _ μA μB μC _ _ _ G hGm hGb
    have h1 : ∀ a, ∫ bc : B × C, G a bc ∂(μB.prod μC) = ∫ c, ∫ b, G a (b, c) ∂μB ∂μC := fun a =>
      integral_prod_symm (G a) (Integrable.of_bound
        ((hGm.comp (measurable_const (a := a).prodMk measurable_id)).aestronglyMeasurable) 1
        (ae_of_all _ fun bc => by rw [Real.norm_eq_abs]; exact hGb _ _))
    refine (integral_congr_ae (ae_of_all _ h1)).trans ?_
    have hm_ac : Measurable fun p : (A × C) × B => G p.1.1 (p.2, p.1.2) :=
      hGm.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    have hint_ac : Integrable (fun p : A × C => ∫ b, G p.1 (b, p.2) ∂μB) (μA.prod μC) := by
      refine Integrable.of_bound hm_ac.stronglyMeasurable.integral_prod_right.aestronglyMeasurable 1
        (ae_of_all _ fun p => ?_)
      have hle := norm_integral_le_of_norm_le_const (μ := μB) (f := fun b => G p.1 (b, p.2)) (C := 1)
        (ae_of_all _ fun b => by rw [Real.norm_eq_abs]; exact hGb _ _)
      rwa [probReal_univ, one_mul] at hle
    exact integral_integral_swap hint_ac
  have hstep_n : ∀ n : ℕ, ∫ u_c, ∫ ω, F u_c n ω ∂P ∂cascadeLaw(ζ) =
      if k = 0 then 1 else 1 - ζ (k - 1) := fun n => by
    rw [hfubini2 cascadeLaw(ζ) (PF.prod PJ) PX (fun u_c ω => F u_c n ω)
      (hmeas_F n) (fun u_c ω => hF_bound u_c n ω)]
    refine (integral_congr_ae (ae_of_all _ fun g =>
      fullCascade_treeOverlap_ge_eq_fixed hN hζ0 hζ1 hmono hC h0 hm hb hb0 hu n g k hk)).trans ?_
    rw [integral_const, probReal_univ, one_smul]
  refine (integral_congr_ae (ae_of_all _ hstep_n)).trans ?_
  rw [integral_const, probReal_univ, one_smul]

end FullCascadeOverlapInvariance

end SpinGlasses
