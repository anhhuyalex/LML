/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PartitioningScheme
public import Mathlib.Topology.MetricSpace.BundledFun
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Large subsets which are close to ultrametric spaces

A set `U` of points of a metric space *embeds with distortion `K` in an ultrametric space* if there
is an ultrametric `d` with `d ≤ K dist` and `dist ≤ K d` on `U`. Let `G` be a monotone functional
which satisfies the growth condition of Talagrand's partitioning scheme. We prove that the chaining
functional is at most a constant times the supremum of `G U` over the finite subsets `U` which embed
in an ultrametric space with the distortion `1 / α`. So the size of a metric space, as measured by
chaining, is found on a subset which looks like the leaves of a tree.

The proof applies the partitioning scheme to this supremum `F`. If the points `s ∈ N` have mutual
distances of more than `ε`, and `U s` is a subset of `B(s, α ε)` with an ultrametric, then the union
of the sets `U s` has an ultrametric for which the points of different sets `U s` have the distance
`2 ε`. For this the diameter of the union has to be at most a constant times `ε`. So `F` satisfies
the growth condition only for the sets of diameter at most `2 ε / α`, and this is enough for the
partitioning scheme.

## Main definitions

* `Metric.HasUltrametricDistortion`: a set embeds with distortion `K` in an ultrametric space.

## Main results

* `PseudoMetric.exists_isUltra_glue`: gluing ultrametrics on the parts of a partition.
* `Metric.HasUltrametricDistortion.exists_metricSpace`: the ultrametric as a metric space.
* `Metric.chainingFunctional_le_iSup_hasUltrametricDistortion`: the bound of the chaining
  functional.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 6.13(c).
-/

open Set
open scoped ENNReal NNReal

public section

variable {T : Type*}

/-- **Gluing ultrametrics.** Let `σ` be a partition of `T`, let `d k` be an ultrametric for every
part, and let `D ≥ 0`. There is an ultrametric which is `min (d k) D` on the part `k` and has the
value `D` for the points of different parts. -/
theorem PseudoMetric.exists_isUltra_glue {κ : Type*} (σ : T → κ) (d : κ → PseudoMetric T ℝ)
    (hd : ∀ k, (d k).IsUltra) {D : ℝ} (hD : 0 ≤ D) :
    ∃ d' : PseudoMetric T ℝ, d'.IsUltra ∧
      (∀ x y, σ x = σ y → d' x y = min (d (σ x) x y) D) ∧ ∀ x y, σ x ≠ σ y → d' x y = D := by
  classical
  let f (x y : T) : ℝ := if σ x = σ y then min (d (σ x) x y) D else D
  have hf0 (x y : T) : 0 ≤ f x y := by
    simp only [f]
    split_ifs
    · exact le_min ((d _).nonneg x y) hD
    · exact hD
  have hfD (x y : T) : f x y ≤ D := by
    simp only [f]
    split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  have hultra (x y z : T) : f x z ≤ max (f x y) (f y z) := by
    by_cases hxy : σ x = σ y
    · by_cases hyz : σ y = σ z
      · simp only [f, hxy, hyz, ite_true, ← min_max_distrib_right]
        exact min_le_min_right D ((hd _).le_sup' x y z)
      · exact le_max_of_le_right ((hfD x z).trans_eq (ite_eq_right hyz).symm)
    · exact le_max_of_le_left ((hfD x z).trans_eq (ite_eq_right hxy).symm)
  refine ⟨⟨f, fun x => by simp [f, hD], fun x y => ?_, fun x y z => (hultra x y z).trans
    (max_le_add_of_nonneg (hf0 x y) (hf0 y z))⟩, ⟨hultra⟩, fun x y h => ite_eq_left h,
      fun x y h => ite_eq_right h⟩
  by_cases hxy : σ x = σ y
  · simp only [f, hxy, ite_true, (d (σ y)).symm x y]
  · simp only [f, hxy, Ne.symm hxy, ite_false]

namespace Metric

variable [PseudoMetricSpace T] {K : ℝ} {A B : Set T}

/-- The set `A` **embeds with distortion `K` in an ultrametric space**: there is an ultrametric `d`
such that `d x y ≤ K dist x y` and `dist x y ≤ K d x y` for all points `x` and `y` of `A`. -/
def HasUltrametricDistortion (K : ℝ) (A : Set T) : Prop :=
  ∃ d : PseudoMetric T ℝ, d.IsUltra ∧
    ∀ x ∈ A, ∀ y ∈ A, d x y ≤ K * dist x y ∧ dist x y ≤ K * d x y

theorem hasUltrametricDistortion_def : HasUltrametricDistortion K A ↔
    ∃ d : PseudoMetric T ℝ, d.IsUltra ∧
      ∀ x ∈ A, ∀ y ∈ A, d x y ≤ K * dist x y ∧ dist x y ≤ K * d x y := by
  rw [HasUltrametricDistortion]

theorem HasUltrametricDistortion.mono (h : HasUltrametricDistortion K B) (hAB : A ⊆ B) :
    HasUltrametricDistortion K A := by
  rw [hasUltrametricDistortion_def] at h ⊢
  exact h.imp fun d hd => ⟨hd.1, fun x hx y hy => hd.2 x (hAB hx) y (hAB hy)⟩

theorem _root_.Set.Subsingleton.hasUltrametricDistortion (hA : A.Subsingleton) (K : ℝ) :
    HasUltrametricDistortion K A :=
  hasUltrametricDistortion_def.2 ⟨⊥, inferInstance, fun x hx y hy => by simp [hA hx hy]⟩

/-- A subset of a metric space which embeds with distortion `K` in an ultrametric space has the
structure of an ultrametric space, with a metric which is comparable with the given one. -/
theorem HasUltrametricDistortion.exists_metricSpace {T : Type*} [MetricSpace T] {A : Set T}
    (h : HasUltrametricDistortion K A) : ∃ m : MetricSpace A, @IsUltrametricDist A m.toDist ∧
      ∀ x y : A, m.dist x y ≤ K * dist (x : T) y ∧ dist (x : T) y ≤ K * m.dist x y := by
  obtain ⟨d, hd, hdA⟩ := hasUltrametricDistortion_def.1 h
  have h0 (x y : A) (hxy : d x y = 0) : x = y := by
    have h1 := (hdA x x.property y y.property).2
    rw [hxy, mul_zero] at h1
    exact Subtype.ext (dist_le_zero.1 h1)
  obtain ⟨m, hm⟩ : ∃ m : MetricSpace A, ∀ x y : A, m.dist x y = d x y :=
    ⟨{ dist := fun x y => d x y
       dist_self := fun x => d.refl x
       dist_comm := fun x y => d.symm x y
       dist_triangle := fun x y z => d.triangle x y z
       eq_of_dist_eq_zero := h0 _ _ }, fun _ _ => rfl⟩
  refine ⟨m, @IsUltrametricDist.mk A m.toDist fun x y z => ?_, fun x y => ?_⟩
  · simpa only [hm] using hd.le_sup' (x : T) y z
  · simpa only [hm] using hdA x x.property y y.property

/-- **Gluing sets which are close to ultrametric spaces.** Let the points `s ∈ N` have mutual
distances of at least `ε`, let the sets `V s ⊆ B(s, α ε)` embed with distortion `1 / α` in
ultrametric spaces, and let the union of these sets have diameter at most `2 ε / α`. Then the union
embeds with distortion `1 / α` in an ultrametric space. -/
theorem HasUltrametricDistortion.biUnion {α ε : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 4) (hε : 0 ≤ ε)
    {N : Set T} (hN : N.Nonempty) (hsep : N.Pairwise fun s t => ε ≤ dist s t) {V : T → Set T}
    (hV : ∀ s ∈ N, V s ⊆ closedBall s (α * ε)) (hVu : ∀ s ∈ N, HasUltrametricDistortion α⁻¹ (V s))
    (hdiam : ∀ x ∈ ⋃ s ∈ N, V s, ∀ y ∈ ⋃ s ∈ N, V s, dist x y ≤ 2 * ε / α) :
    HasUltrametricDistortion α⁻¹ (⋃ s ∈ N, V s) := by
  classical
  obtain ⟨s₀, hs₀⟩ := hN
  simp only [hasUltrametricDistortion_def] at hVu ⊢
  choose! d hd hdV using hVu
  -- `σ x` is the point `s` with `x ∈ V s`.
  let σ (x : T) : N := if h : ∃ s ∈ N, x ∈ V s then ⟨h.choose, h.choose_spec.1⟩ else ⟨s₀, hs₀⟩
  have hσ {x : T} (hx : x ∈ ⋃ s ∈ N, V s) : x ∈ V (σ x) := by
    have h : ∃ s ∈ N, x ∈ V s := by simpa using hx
    simp only [σ, dite_eq_left h]
    exact h.choose_spec.2
  obtain ⟨d', hd', h1, h2⟩ := PseudoMetric.exists_isUltra_glue σ (fun s => d s)
    (fun s => hd s s.property) (by positivity : 0 ≤ 2 * ε)
  refine ⟨d', hd', fun x hx y hy => ?_⟩
  have hxs := mem_closedBall.1 (hV _ (σ x).property (hσ hx))
  have hys := mem_closedBall.1 (hV _ (σ y).property (hσ hy))
  by_cases hxy : σ x = σ y
  · have h3 := hdV _ (σ x).property x (hσ hx) y (hxy ▸ hσ hy)
    rw [← hxy] at hys
    have h4 : d (σ x) x y ≤ 2 * ε := by
      refine h3.1.trans ?_
      rw [inv_mul_le_iff₀ hα0]
      linarith [dist_triangle_right x y (σ x)]
    rwa [h1 x y hxy, min_eq_left h4]
  · have h3 := hsep (σ x).property (σ y).property (Subtype.val_injective.ne hxy)
    have h4 := dist_triangle4_left (σ x : T) x y (σ y)
    rw [h2 x y hxy, inv_mul_eq_div, le_div_iff₀ hα0]
    refine ⟨?_, (hdiam x hx y hy).trans_eq (by field_simp)⟩
    have h5 := dist_triangle4 (σ x : T) x y (σ y)
    rw [dist_comm (σ x : T) x] at h5
    nlinarith only [h3, h5, hxs, hys, hα, hε]

/-- One step of the growth condition: if every ball `B(s, α ε)`, `s ∈ N`, contains a nonempty finite
subset `V` of `A` which embeds with distortion `1 / α` in an ultrametric space, with `b ≤ G V`, then
`A` contains such a set `U` with `c / 2 * ε * √(log |N|) + b ≤ G U`. -/
private lemma ofReal_add_le_iSup {G : Set T → ℝ≥0∞} (hG : Monotone G) {c α ε : ℝ} (hα0 : 0 < α)
    (hα : α ≤ 1 / 4) (hε : 0 < ε) (h : ∀ ε, 0 < ε → HasSeparatedGrowthAt G c (4 * α) ε) {A : Set T}
    (hA : ∀ s ∈ A, ∀ t ∈ A, dist s t ≤ 2 * ε / α) {N : Finset T} (hN : N.Nonempty)
    (hsep : (N : Set T).Pairwise fun s t => ε < dist s t) {b : ℝ≥0∞}
    (hV : ∀ s ∈ N, ∃ V : Finset T, V.Nonempty ∧ (V : Set T) ⊆ A ∩ closedBall s (α * ε) ∧
      HasUltrametricDistortion α⁻¹ (V : Set T) ∧ b ≤ G V) :
    ENNReal.ofReal (c / 2 * ε * √(Real.log N.card)) + b ≤ ⨆ (U : Finset T) (_ : (U : Set T) ⊆ A)
      (_ : HasUltrametricDistortion α⁻¹ (U : Set T)), G U := by
  classical
  choose! V hVne hVA hVu hVb using hV
  choose! q hq using hVne
  have hVU {s : T} (hs : s ∈ N) : (V s : Set T) ⊆ N.biUnion V :=
    Finset.coe_subset.2 (Finset.subset_biUnion_of_mem V hs)
  have hUA : (N.biUnion V : Set T) ⊆ A := by
    rw [Finset.coe_biUnion]
    exact iUnion₂_subset fun s hs => (hVA s hs).trans inter_subset_left
  refine le_iSup₂_of_le (N.biUnion V) hUA (le_iSup_of_le ?_ ?_)
  · rw [Finset.coe_biUnion] at hUA ⊢
    exact .biUnion hα0 hα hε.le hN (hsep.mono' fun _ _ => le_of_lt)
      (fun s hs => (hVA s hs).trans inter_subset_right) hVu
      fun x hx y hy => hA x (hUA hx) y (hUA hy)
  have hqs {s : T} (hs : s ∈ N) : dist (q s) s ≤ α * ε :=
    mem_closedBall.1 (hVA s hs (hq s hs)).2
  have hqsep {s t : T} (hs : s ∈ N) (ht : t ∈ N) (hst : s ≠ t) : ε / 2 < dist (q s) (q t) := by
    have h1 := hsep hs ht hst
    have h2 := dist_triangle4 s (q s) (q t) t
    rw [dist_comm s (q s)] at h2
    nlinarith only [h1, h2, hqs hs, hqs ht, hα, hε]
  have hqinj : InjOn q N := fun s hs t ht hst => by
    by_contra hne
    have h1 := hqsep hs ht hne
    rw [hst, dist_self] at h1
    linarith
  have h1 := h (ε / 2) (by positivity) (N.biUnion V : Set T) (N.image q) (hN.image q)
    (fun x hx => ?_) (fun x hx y hy hxy => ?_) b fun x hx => ?_
  · rw [Finset.card_image_of_injOn hqinj] at h1
    exact le_trans (by gcongr ENNReal.ofReal (?_ * _) + _; linarith) h1
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact hVU hs (hq s hs)
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact hqsep hs ht fun hst => hxy (by rw [hst])
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    refine (hVb s hs).trans (hG (subset_inter (hVU hs) fun y hy => mem_closedBall.2 ?_))
    have h2 := mem_closedBall.1 (hVA s hs hy).2
    linarith [dist_triangle_right y (q s) s, hqs hs]

/-- The supremum of `G U` over the finite subsets of `A` which embed with distortion `1 / α` in an
ultrametric space satisfies the growth condition at the scale `ε` for the sets of diameter at most
`2 ε / α`. -/
private lemma hasSeparatedGrowthOn_iSup {G : Set T → ℝ≥0∞} (hG : Monotone G) {c α ε : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 4) (hε : 0 < ε)
    (h : ∀ ε, 0 < ε → HasSeparatedGrowthAt G c (4 * α) ε) {A : Set T}
    (hA : ∀ s ∈ A, ∀ t ∈ A, dist s t ≤ 2 * ε / α) :
    HasSeparatedGrowthOn (fun A => ⨆ (U : Finset T) (_ : (U : Set T) ⊆ A)
      (_ : HasUltrametricDistortion α⁻¹ (U : Set T)), G U) (c / 2) α ε A := by
  intro N hN hNA hsep b hb
  dsimp only at hb ⊢
  have hone {s : T} (hs : s ∈ N) {a : ℝ≥0∞} (ha : a ≤ G {s}) : ∃ V : Finset T, V.Nonempty ∧
      (V : Set T) ⊆ A ∩ closedBall s (α * ε) ∧ HasUltrametricDistortion α⁻¹ (V : Set T) ∧
        a ≤ G V := by
    refine ⟨{s}, Finset.singleton_nonempty s, ?_, ?_, by rwa [Finset.coe_singleton]⟩
    · simpa using ⟨hNA hs, (by positivity : 0 ≤ α * ε)⟩
    · rw [Finset.coe_singleton]
      exact subsingleton_singleton.hasUltrametricDistortion _
  rcases eq_or_ne b 0 with rfl | hb0
  · exact ofReal_add_le_iSup hG hα0 hα hε h hA hN hsep fun s hs => hone hs zero_le
  rw [← ENNReal.iSup_lt_eq_self b,
    ENNReal.add_biSup' (p := fun a => a < b) ⟨0, pos_iff_ne_zero.2 hb0⟩]
  refine iSup₂_le fun a ha => ofReal_add_le_iSup hG hα0 hα hε h hA hN hsep fun s hs => ?_
  have h1 := ha.trans_le (hb s hs)
  simp only [lt_iSup_iff] at h1
  obtain ⟨V, hVA, hVu, hV⟩ := h1
  rcases V.eq_empty_or_nonempty with rfl | hVne
  · exact hone hs (hV.le.trans (hG (by simp)))
  · exact ⟨V, hVne, hVA, hVu, hV.le⟩

/-- **Chaining is controlled by subsets which are close to ultrametric spaces.** Let the monotone
functional `G` satisfy the growth condition for the balls of radius `4 α ε` at all scales `ε`. Then
the chaining functional `γ_α(T)` is at most a constant times the supremum of `G U` over the finite
sets `U` which embed with distortion `1 / α` in an ultrametric space. -/
theorem chainingFunctional_le_iSup_hasUltrametricDistortion {G : Set T → ℝ≥0∞} (hG : Monotone G)
    {c : ℝ} (hc : 0 < c) {α : ℝ≥0} (hα0 : 0 < α) (hα : α ≤ 1 / 4)
    (h : ∀ ε, 0 < ε → HasSeparatedGrowthAt G c (4 * α) ε) :
    chainingFunctional α T ≤ ENNReal.ofReal ((4 + 8 / α) / c) *
      ⨆ (U : Finset T) (_ : HasUltrametricDistortion (α : ℝ)⁻¹ (U : Set T)), G U := by
  have hα' : (α : ℝ) ≤ 1 / 4 := by exact_mod_cast hα
  have hα2 : α ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  refine (chainingFunctional_le_of_hasSeparatedGrowthOn (fun A B hAB => ?_) (half_pos hc) hα0 hα2
    fun ε hε A hA => hasSeparatedGrowthOn_iSup hG hα0 hα' hε h hA).trans_eq ?_
  · exact iSup_mono fun U => iSup_mono' fun hU => ⟨hU.trans hAB, le_rfl⟩
  · simp only [subset_univ, iSup_true]
    congr 2
    field_simp
    ring

end Metric

end
