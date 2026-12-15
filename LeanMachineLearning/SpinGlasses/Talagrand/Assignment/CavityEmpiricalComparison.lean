/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityRatioMonotonicity
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.UniformCostWeights
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpirical
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CoordinateAverageBound

/-!
# Column ratios of a weight matrix and of a submatrix

In the random assignment problem (Talagrand, Chapter 7) the column ratio of the column `j` in the
system with rows `S` and columns `T` is `u(j) = Z(S, T - j) / Z(S, T)`. We compare the empirical
measure of these ratios with the one of a smaller system, obtained by removing a bounded number of
rows and columns. Without any probability, the quadratic transport cost between the two empirical
measures is at most a constant divided by the number of columns. With Theorems 7.5.1 and 7.1.2 this
gives the convergence of the empirical measure of the smaller system to the limit law `μ` of the
column ratios. The computation of the limit of the energy per row uses this convergence: the system
without one row is independent of the weights of that row.

## Main statements

* `colRatio_le_colRatio_of_subset_rows`, `colRatio_le_colRatio_of_subset_cols`: monotonicity of the
  column ratios under the removal of sets of rows and columns.
* `sum_sq_sub_colRatio_le_of_subset`: the squared differences of the column ratios of the two
  systems sum to at most the number of removed rows and columns.
* `transportCost_empirical_colRatio_comp_embedding_le`: the deterministic bound `(r + 2 s) / M`
  for the transport cost between the two empirical measures.
* `tendsto_lintegral_transportCost_empirical_colRatio_of_row_removed`: the convergence of the
  empirical measure of the smaller system.

## Implementation notes

It is not proved that the transport cost from a general measure `μ` to the random empirical measure
is a measurable function of the weights, so its integral is a lower integral. This integral is not
additive in general. We therefore compare with the full system pointwise, where the error is a
constant, and only then integrate.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Sections 7.4 and 7.5.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal EmbeddingSum SpinGlasses.Assignment

namespace SpinGlasses

/-! ### Removing several rows and columns -/

section Removal

variable {ι κ R : Type*} [DecidableEq κ] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R] {a : ι → κ → R} {S S' : Finset ι} {T T' : Finset κ}

/-- Removing a set of rows increases every column ratio. -/
theorem colRatio_le_colRatio_of_subset_rows (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) (hS : S' ⊆ S)
    (j : κ) : colRatio[a](S, T, j) ≤ colRatio[a](S', T, j) := by
  classical
  have h : ∀ D : Finset ι, colRatio[a](S, T, j) ≤ colRatio[a](S \ D, T, j) := fun D => by
    induction D using Finset.induction_on with
    | empty => rw [sdiff_empty]
    | insert i D _ ih =>
      rw [sdiff_insert]
      exact ih.trans (embeddingSum_erase_div_le_erase_row_div
        (fun x hx y hy => ha x (sdiff_subset hx) y hy) i j)
  have h' := h (S \ S')
  rwa [Finset.sdiff_sdiff_eq_self hS] at h'

/-- Removing a set of columns decreases the ratio of every column that stays. -/
theorem colRatio_le_colRatio_of_subset_cols (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) (hT : T' ⊆ T)
    {j : κ} (hj : j ∈ T') : colRatio[a](S, T', j) ≤ colRatio[a](S, T, j) := by
  have h : ∀ D : Finset κ, j ∉ D → colRatio[a](S, T \ D, j) ≤ colRatio[a](S, T, j) := fun D => by
    induction D using Finset.induction_on with
    | empty => rw [sdiff_empty]; exact fun _ => le_rfl
    | insert l D _ ih =>
      intro hjD
      rw [mem_insert, not_or] at hjD
      rw [sdiff_insert]
      exact (embeddingSum_erase_erase_div_le
        (fun x hx y hy => ha x hx y (sdiff_subset hy)) hjD.1).trans (ih hjD.2)
  have h' := h (T \ T') fun h => (mem_sdiff.1 h).2 hj
  rwa [Finset.sdiff_sdiff_eq_self hT] at h'

/-- **Removing rows and columns, deterministic bound.** If the system `(S', T')` is contained in
`(S, T)`, the squared differences of the column ratios of the columns in `T'` sum to at most
the number of removed rows plus the number of removed columns. This extends the pointwise content
of Talagrand's (7.46) and (7.47) from one removal to any number. -/
theorem sum_sq_sub_colRatio_le_of_subset (ha : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y) (hS : S' ⊆ S)
    (hT : T' ⊆ T) (hZ : Z[a](S, T) ≠ 0) (hZ' : Z[a](S', T') ≠ 0) :
    ∑ j ∈ T', (colRatio[a](S, T, j) - colRatio[a](S', T', j)) ^ 2 ≤
      ((#S - #S' + (#T - #T') : ℕ) : R) := by
  have haS : ∀ x ∈ S', ∀ y ∈ T, 0 ≤ a x y := fun x hx => ha x (hS hx)
  have haT : ∀ x ∈ S', ∀ y ∈ T', 0 ≤ a x y := fun x hx y hy => haS x hx y (hT hy)
  have hZm : Z[a](S', T) ≠ 0 := ((lt_of_le_of_ne (embeddingSum_nonneg haT) hZ'.symm).trans_le
    (embeddingSum_mono haS hT)).ne'
  have hcard : ∀ {U : Finset ι} {V : Finset κ}, Z[a](U, V) ≠ 0 → #U ≤ #V := fun h => by
    by_contra h'
    exact h (embeddingSum_eq_zero_of_card_lt a (by omega))
  have hST := hcard hZ
  have hST' := hcard hZ'
  have hcS := card_le_card hS
  have hcT := card_le_card hT
  -- compare both ratios with the ratio `v j` of the system `(S', T)`, which is the largest
  have hrow : ∑ j ∈ T', (colRatio[a](S', T, j) - colRatio[a](S, T, j)) ≤ (#S : R) - #S' := by
    calc _ ≤ ∑ j ∈ T, (colRatio[a](S', T, j) - colRatio[a](S, T, j)) :=
          sum_le_sum_of_subset_of_nonneg hT fun j _ _ =>
            sub_nonneg.2 (colRatio_le_colRatio_of_subset_rows ha hS j)
      _ = _ := by
          rw [sum_sub_distrib, sum_embeddingSum_erase_div a hZm, sum_embeddingSum_erase_div a hZ,
            Nat.cast_sub (hcS.trans hST), Nat.cast_sub hST]
          ring
  have hcol : ∑ j ∈ T', (colRatio[a](S', T, j) - colRatio[a](S', T', j)) ≤ (#T : R) - #T' := by
    calc _ ≤ ∑ j ∈ T, colRatio[a](S', T, j) - ∑ j ∈ T', colRatio[a](S', T', j) := by
          rw [sum_sub_distrib]
          gcongr
          exact fun _ _ _ => embeddingSum_erase_div_nonneg haS
      _ = _ := by
          rw [sum_embeddingSum_erase_div a hZm, sum_embeddingSum_erase_div a hZ',
            Nat.cast_sub (hcS.trans hST), Nat.cast_sub hST']
          ring
  calc ∑ j ∈ T', (colRatio[a](S, T, j) - colRatio[a](S', T', j)) ^ 2
      ≤ ∑ j ∈ T', ((colRatio[a](S', T, j) - colRatio[a](S, T, j)) +
          (colRatio[a](S', T, j) - colRatio[a](S', T', j))) := by
        refine sum_le_sum fun j hj => ?_
        have h1 := colRatio_le_colRatio_of_subset_rows ha hS j
        have h2 := colRatio_le_colRatio_of_subset_cols haS hT hj
        have h3 := embeddingSum_erase_div_nonneg (j := j) ha
        have h4 := embeddingSum_erase_div_le_one (j := j) haS
        have h5 := embeddingSum_erase_div_nonneg (j := j) haT
        generalize colRatio[a](S, T, j) = u at *
        generalize colRatio[a](S', T, j) = v at *
        generalize colRatio[a](S', T', j) = w at *
        rw [← sq_abs]
        have h6 : |u - w| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
        have h7 : |u - w| ≤ (v - u) + (v - w) := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
        exact (pow_le_of_le_one (abs_nonneg _) h6 two_ne_zero).trans h7
    _ ≤ (#S - #S') + (#T - #T') := by
        rw [sum_add_distrib]
        exact add_le_add hrow hcol
    _ = _ := by rw [Nat.cast_add, Nat.cast_sub hcS, Nat.cast_sub hcT]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- A column ratio of a subsystem, given by embeddings of its rows and columns, is a column ratio of
the large weight matrix. -/
theorem colRatio_comp_embedding {ι' κ' : Type*} [DecidableEq κ'] (a : ι → κ → R) (e : ι' ↪ ι)
    (f : κ' ↪ κ) (S : Finset ι') (T : Finset κ') (j : κ') :
    colRatio[fun x y => a (e x) (f y)](S, T, j) = colRatio[a](S.map e, T.map f, f j) := by
  rw [embeddingSum_comp, embeddingSum_comp, map_erase]

end Removal

/-! ### Transport cost between the empirical measures of a system and of a subsystem -/

section Empirical

variable {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [DecidableEq κ]
  [DecidableEq κ']

/-- **Empirical measures of a system and of a subsystem, deterministic bound.** Let the matrix `a`
have positive entries and let a subsystem be given by embeddings `e` of its rows and `f` of its
columns. The quadratic transport cost between the empirical measures of the column ratios of the two
systems is at most `(r + 2 s) / M`, where `r` rows and `s` columns are removed and `M` is the number
of columns of the large system. -/
theorem transportCost_empirical_colRatio_comp_embedding_le [Nonempty κ'] {a : ι → κ → ℝ}
    (ha : ∀ x y, 0 < a x y) (e : ι' ↪ ι) (f : κ' ↪ κ) (h : Fintype.card ι ≤ Fintype.card κ)
    (h' : Fintype.card ι' ≤ Fintype.card κ') :
    transportCost (fun x y : ℝ => edist x y ^ 2)
        (empiricalMeasure fun j : κ => colRatio[a](univ, univ, j))
        (empiricalMeasure fun j : κ' => colRatio[fun x y => a (e x) (f y)](univ, univ, j)) ≤
      ((Fintype.card ι - Fintype.card ι' + 2 * (Fintype.card κ - Fintype.card κ') : ℕ) : ℝ≥0∞) /
        Fintype.card κ := by
  have hpt : ∀ x y : ℝ, edist x y ^ 2 = ENNReal.ofReal ((x - y) ^ 2) := fun x y => by
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have ha0 : ∀ (S : Finset ι) (T : Finset κ), ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y :=
    fun _ _ x _ y _ => (ha x y).le
  have hZ : Z[a](univ, univ) ≠ 0 :=
    (embeddingSum_pos (fun x _ y _ => ha x y) (by simpa using h)).ne'
  have hZ' : Z[a](univ.map e, univ.map f) ≠ 0 :=
    (embeddingSum_pos (fun x _ y _ => ha x y) (by simpa using h')).ne'
  have hsum : ∑ k : κ', edist (colRatio[a](univ, univ, f k))
      (colRatio[fun x y => a (e x) (f y)](univ, univ, k)) ^ 2 ≤
      ((Fintype.card ι - Fintype.card ι' + (Fintype.card κ - Fintype.card κ') : ℕ) : ℝ≥0∞) := by
    have hsq := sum_sq_sub_colRatio_le_of_subset (ha0 univ univ) (subset_univ (univ.map e))
      (subset_univ (univ.map f)) hZ hZ'
    rw [sum_map] at hsq
    simp only [card_univ, card_map] at hsq
    simp only [hpt, colRatio_comp_embedding]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hsq
  refine (transportCost_empiricalMeasure_le_of_embedding (measurable_edist.pow_const 2) _ _ f
    (D := 1) fun i _ k => ?_).trans ?_
  · rw [colRatio_comp_embedding, hpt, ENNReal.ofReal_le_one, sq_le_one_iff_abs_le_one]
    have h1 := embeddingSum_erase_div_nonneg (j := i) (ha0 univ univ)
    have h2 := embeddingSum_erase_div_le_one (j := i) (ha0 univ univ)
    have h3 := embeddingSum_erase_div_nonneg (j := f k) (ha0 (univ.map e) (univ.map f))
    have h4 := embeddingSum_erase_div_le_one (j := f k) (ha0 (univ.map e) (univ.map f))
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  · rw [ENNReal.div_eq_inv_mul]
    gcongr
    refine (add_le_add_left hsum _).trans_eq ?_
    push_cast
    ring

omit [DecidableEq κ] [DecidableEq κ'] in
/-- The law of a submatrix of the weight matrix is the weight matrix law at the same scale. For the
lower integral of a function that need not be measurable this gives an inequality. -/
theorem lintegral_weightMatrixLaw_le_lintegral_comp_embedding (γ : ℝ) (e : ι' ↪ ι) (f : κ' ↪ κ)
    (F : (ι' → κ' → ℝ) → ℝ≥0∞) :
    ∫⁻ b, F b ∂weightMatrixLaw[ι', κ', γ] ≤
      ∫⁻ a, F (fun x y => a (e x) (f y)) ∂weightMatrixLaw[ι, κ, γ] := by
  have hmp : MeasurePreserving (fun (a : ι → κ → ℝ) x y => a (e x) (f y))
      weightMatrixLaw[ι, κ, γ] weightMatrixLaw[ι', κ', γ] :=
    (measurePreserving_pi (fun _ : ι' => Measure.pi fun _ : κ => weightLaw[γ]) _ fun _ =>
      measurePreserving_pi_comp_injective _ f.injective).comp
      (measurePreserving_pi_comp_injective _ e.injective)
  rw [← hmp.map_eq]
  exact lintegral_map_le F hmp.measurable.aemeasurable

/-- **Empirical measure of a subsystem, fixed size.** A subsystem is given by embeddings `e` of its
rows and `f` of its columns. For any two measures `μ` and `ρ`, the expected transport cost from `μ`
to the empirical measure of the column ratios of the subsystem is at most
`4 Δ(ρ, μ) + 4 E Δ(μ_N, ρ) + 2 (r + 2 s) / M`, where `μ_N` is the empirical measure of the full
system, which has `M` columns, and `r` rows and `s` columns are removed. -/
theorem lintegral_transportCost_empirical_colRatio_le_of_embedding [Nonempty κ'] {γ : ℝ}
    (hγ : 0 ≤ γ) (e : ι' ↪ ι) (f : κ' ↪ κ) (h : Fintype.card ι ≤ Fintype.card κ)
    (h' : Fintype.card ι' ≤ Fintype.card κ') (μ ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    ∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2) μ
        (empiricalMeasure fun j : κ' => colRatio[b](univ, univ, j)) ∂weightMatrixLaw[ι', κ', γ] ≤
      4 * transportCost (fun x y : ℝ => edist x y ^ 2) ρ μ +
        4 * ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2)
          (empiricalMeasure fun j : κ => colRatio[a](univ, univ, j)) ρ ∂weightMatrixLaw[ι, κ, γ] +
        2 * (((Fintype.card ι - Fintype.card ι' +
          2 * (Fintype.card κ - Fintype.card κ') : ℕ) : ℝ≥0∞) / Fintype.card κ) := by
  have : Nonempty κ := Nonempty.map f inferInstance
  have hpos : ∀ᵐ a ∂weightMatrixLaw[ι, κ, γ], ∀ x y, 0 < a x y :=
    ae_forall_forall_pi_pi ((ProbabilityTheory.ae_map_exp_neg_mul_mem_Icc hγ).mono
      fun _ ht => (Real.exp_pos _).trans_le ht.1)
  set E : ℝ≥0∞ := ((Fintype.card ι - Fintype.card ι' +
    2 * (Fintype.card κ - Fintype.card κ') : ℕ) : ℝ≥0∞) / Fintype.card κ
  refine (lintegral_weightMatrixLaw_le_lintegral_comp_embedding γ e f _).trans ?_
  calc _ ≤ ∫⁻ a, (4 * transportCost (fun x y : ℝ => edist x y ^ 2)
            (empiricalMeasure fun j : κ => colRatio[a](univ, univ, j)) ρ +
          (4 * transportCost (fun x y : ℝ => edist x y ^ 2) ρ μ + 2 * E))
          ∂weightMatrixLaw[ι, κ, γ] := by
        refine lintegral_mono_ae (hpos.mono fun a ha => ?_)
        have hdet := transportCost_empirical_colRatio_comp_embedding_le ha e f h h'
        rw [transportCost_edist_sq_comm, transportCost_edist_sq_comm ρ μ]
        rw [transportCost_edist_sq_comm] at hdet
        refine (transportCost_edist_sq_le_three_step _
          (empiricalMeasure fun j : κ => colRatio[a](univ, univ, j)) ρ μ).trans ?_
        calc _ ≤ 2 * E + _ + _ := by gcongr
          _ = _ := by ring
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ (by norm_num)]
        ring

end Empirical

/-! ### The limit along the sizes of Theorem 7.1.2 -/

section Limit

open Filter Topology

variable {α β : ℝ}

/-- **Empirical measure after the removal of rows and columns, limit.** Let `M(N) = ⌊N (1 + α)⌋` and
let `μ_N` be the empirical measure of the column ratios of the `N × M(N)` system at the weight scale
`β N`. If `E Δ(μ_N, ρ_N) → 0` and `Δ(ρ_N, μ) → 0`, then for every `r ≥ 1` the empirical measure `η`
of the column ratios of the `n × M(n + 1)` system at the weight scale `β (n + r)` satisfies
`E Δ(μ, η) → 0`. Theorem 7.5.1 supplies the first hypothesis with `ρ_N = μ'_N`, and Theorem 7.1.2
supplies the second. -/
theorem tendsto_lintegral_transportCost_empirical_colRatio_of_row_removed (hα : 0 ≤ α)
    (hβ : 0 ≤ β) {μ : Measure ℝ} {ρ : ℕ → Measure ℝ} [∀ N, IsFiniteMeasure (ρ N)]
    (hμρ : Tendsto (fun N : ℕ => ∫⁻ a : Fin N → Fin ⌊(N : ℝ) * (1 + α)⌋₊ → ℝ,
      transportCost (fun x y : ℝ => edist x y ^ 2)
        (empiricalMeasure fun j : Fin ⌊(N : ℝ) * (1 + α)⌋₊ => colRatio[a](univ, univ, j)) (ρ N)
      ∂weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N]) atTop (𝓝 0))
    (hρ : Tendsto (fun N : ℕ => transportCost (fun x y : ℝ => edist x y ^ 2) (ρ N) μ)
      atTop (𝓝 0))
    {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ => ∫⁻ a : Fin n → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
        transportCost (fun x y : ℝ => edist x y ^ 2) μ
          (empiricalMeasure fun j : Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ =>
            colRatio[a](univ, univ, j))
        ∂weightMatrixLaw[Fin n, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + r : ℕ) : ℝ)])
      atTop (𝓝 0) := by
  let M (N : ℕ) : ℕ := ⌊(N : ℝ) * (1 + α)⌋₊
  have hMN : ∀ N, N ≤ M N := fun N =>
    Nat.le_floor (by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hmono : ∀ n, M (n + 1) ≤ M (n + r) := fun n => Nat.floor_le_floor (by gcongr)
  -- the number of removed columns is bounded
  let C : ℕ := r + 2 * (⌈(r : ℝ) * (1 + α)⌉₊ + 1)
  have hcols : ∀ n, M (n + r) - M (n + 1) ≤ ⌈(r : ℝ) * (1 + α)⌉₊ + 1 := fun n => by
    have h1 : (M (n + r) : ℝ) ≤ ((n + r : ℕ) : ℝ) * (1 + α) := Nat.floor_le (by positivity)
    have h2 : ((n + 1 : ℕ) : ℝ) * (1 + α) - 1 < M (n + 1) := Nat.sub_one_lt_floor _
    have h3 : (r : ℝ) * (1 + α) ≤ ⌈(r : ℝ) * (1 + α)⌉₊ := Nat.le_ceil _
    have h4 : M (n + r) < M (n + 1) + (⌈(r : ℝ) * (1 + α)⌉₊ + 1) := by
      rw [← Nat.cast_lt (α := ℝ)]; push_cast at h1 h2 ⊢; nlinarith
    omega
  have hbound : ∀ n : ℕ, _ := fun n : ℕ =>
    have : Nonempty (Fin (M (n + 1))) := ⟨⟨0, (Nat.succ_pos n).trans_le (hMN (n + 1))⟩⟩
    lintegral_transportCost_empirical_colRatio_le_of_embedding
      (γ := β * ((n + r : ℕ) : ℝ)) (by positivity)
      (Fin.castLEEmb (Nat.le_add_right n r)) (Fin.castLEEmb (hmono n))
      (by simpa using hMN (n + r)) (by simpa using (Nat.le_succ n).trans (hMN (n + 1)))
      μ (ρ (n + r))
  have hshift : Tendsto (fun n : ℕ => n + r) atTop atTop := tendsto_add_atTop_nat r
  have hC : Tendsto (fun n : ℕ => (C : ℝ≥0∞) * ((n : ℝ≥0∞))⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (ENNReal.natCast_ne_top C))
  have hlim := ((ENNReal.Tendsto.const_mul (hρ.comp hshift) (a := 4) (Or.inr (by norm_num))).add
    (ENNReal.Tendsto.const_mul (hμρ.comp hshift) (a := 4) (Or.inr (by norm_num)))).add
    (ENNReal.Tendsto.const_mul (hC.comp hshift) (a := 2) (Or.inr (by norm_num)))
  simp only [mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => (hbound n).trans ?_
  simp only [Function.comp_apply, Fintype.card_fin]
  gcongr
  rw [div_eq_mul_inv]
  gcongr
  · have := hcols n
    dsimp only [C, M] at this ⊢
    omega
  · exact hMN (n + r)

end Limit

end SpinGlasses
