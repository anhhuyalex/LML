/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Distributions.Gaussian.Stein.DependencyGraph
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WassersteinWeakConvergence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LocalDependenceThirdMoment
import LeanMachineLearning.ForMathlib.Probability.Independence.IntegralIndepFun
import LeanMachineLearning.ForMathlib.Probability.Moments.MultilinearMonomials
import LeanMachineLearning.ForMathlib.Probability.Moments.OverlappingProducts
import TauCeti.Probability.Independence.Integration

/-!
# Normal approximation of multilinear sums

Let `Y e` be independent centred random variables with unit variance, and let `E k` be distinct
nonempty finite sets of indices. The sum `∑ k, c k * ∏ e ∈ E k, Y e` has variance `∑ k, c k ^ 2`.
If every set `E k` meets at most `D` of the others and itself, the terms are only locally dependent,
and the sum is close to a Gaussian variable as soon as no coefficient dominates. Only third moments
of the `Y e` are needed.

The example in van Handel's notes is `n^{-1/2} (Y₁ Y₂ + Y₂ Y₃ + ⋯ + Yₙ Y₁)`. The sets are then the
pairs `{i, σ i}` for the cyclic shift `σ`, and each of them meets three.

## Main results

* `ProbabilityTheory.iIndepFun.isDependencyGraph_mul_finsetProd`: the sets that meet `E k` are
  a dependency graph for the terms.
* `ProbabilityTheory.iIndepFun.wassersteinEDist_map_sum_mul_finsetProd_le`: the normal
  approximation of `∑ k, c k * ∏ e ∈ E k, Y e`.
* `ProbabilityTheory.iIndepFun.wassersteinEDist_map_sum_mul_comp_perm_le`: the case of
  `n^{-1/2} ∑ i, Y i * Y (σ i)` for a permutation `σ`.
* `ProbabilityTheory.tendstoInDistribution_sum_mul_comp_perm`: the central limit theorem for these
  sums.

## References

* L. H. Y. Chen, Q.-M. Shao, *Normal approximation under local dependence*, Annals of Probability 32
  (2004), 1985–2028.
* R. van Handel, *Probability in High Dimension*, Problem 9.11.
-/

open Filter MeasureTheory Finset TauCeti TauCeti.Probability
open scoped ENNReal Topology

public section

namespace ProbabilityTheory

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : ι → Ω → ℝ}

/-- **The dependency graph of products over finite sets.** If the `Y e` are independent and the sets
`E k` are not empty, two groups of products `c k * ∏ e ∈ E k, Y e` are independent if no set of the
first group meets a set of the second. -/
theorem iIndepFun.isDependencyGraph_mul_finsetProd [Fintype κ] [DecidableEq ι]
    (hY : iIndepFun Y P) (hm : ∀ e, AEMeasurable (Y e) P) {E : κ → Finset ι}
    (hE0 : ∀ k, (E k).Nonempty) (c : κ → ℝ) :
    IsDependencyGraph P (fun k ω ↦ c k * ∏ e ∈ E k, Y e ω)
      fun k ↦ {l | ¬Disjoint (E k) (E l)} := by
  refine isDependencyGraph_def.2 ⟨fun k ↦ by simpa using (hE0 k).ne_empty,
    fun k l ↦ by simp [disjoint_comm], fun A B hAB ↦ ?_⟩
  have h := hY.indepFun_finset_prod_of_disjoint hm (E := E) (A := A) (B := B)
    fun a ha b hb ↦ by simpa using hAB a ha b hb
  exact h.comp (φ := fun u (k : A) ↦ c k * u k) (ψ := fun u (k : B) ↦ c k * u k)
    (by fun_prop) (by fun_prop)

/-- **Normal approximation of multilinear sums.** Let `Y e` be independent centred variables with
unit variance and finite third moments, and let `E k` be distinct nonempty finite sets, each of
which meets at most `D` of these sets, itself included. With `σ² = ∑ k, c k ^ 2`, the law of
`(∑ k, c k * ∏ e ∈ E k, Y e) / σ` is at Wasserstein distance at most
`5 D³ ∑ k, |c k|³ ∏ e ∈ E k, 𝔼 |Y e|³ / σ³` from `N(0, 1)`. -/
theorem iIndepFun.wassersteinEDist_map_sum_mul_finsetProd_le [Fintype κ] [DecidableEq ι]
    (hY : iIndepFun Y P) (h3 : ∀ e, MemLp (Y e) 3 P) (h1 : ∀ e, ∫ ω, Y e ω ∂P = 0)
    (h2 : ∀ e, ∫ ω, Y e ω ^ 2 ∂P = 1) {E : κ → Finset ι} (hE : Function.Injective E)
    (hE0 : ∀ k, (E k).Nonempty) {D : ℕ} (hD : ∀ k, #{l | ¬Disjoint (E k) (E l)} ≤ D)
    {c : κ → ℝ} {σ : ℝ} (hσ : 0 < σ) (hc : ∑ k, c k ^ 2 = σ ^ 2) :
    wassersteinEDist 1 (P.map fun ω ↦ (∑ k, c k * ∏ e ∈ E k, Y e ω) / σ) (gaussianReal 0 1) ≤
      ENNReal.ofReal (5 * D ^ 3 * (∑ k, |c k| ^ 3 * ∏ e ∈ E k, ∫ ω, |Y e ω| ^ 3 ∂P) / σ ^ 3) := by
  have := hY.isProbabilityMeasure
  have hm (e : ι) : AEMeasurable (Y e) P := (h3 e).aestronglyMeasurable.aemeasurable
  have h0 (k : κ) : ∫ ω, c k * ∏ e ∈ E k, Y e ω ∂P = 0 := by
    rw [integral_const_mul, hY.integral_finsetProd _ fun e _ ↦ hm e]
    obtain ⟨e, he⟩ := hE0 k
    rw [prod_eq_zero he (h1 e), mul_zero]
  have hvar := (hY.variance_sum_mul_finsetProd hm h1 h2 hE hE0 c).trans hc
  refine (wassersteinEDist_map_sum_le_of_isDependencyGraph
    (hY.isDependencyGraph_mul_finsetProd hm hE0 c)
    (fun k ↦ (hY.memLp_finsetProd (E k) fun e _ ↦ h3 e).const_mul (c k)) h0 hσ hvar hD).trans_eq ?_
  have hk (k : κ) : ∫ ω, |c k * ∏ e ∈ E k, Y e ω| ^ 3 ∂P =
      |c k| ^ 3 * ∏ e ∈ E k, ∫ ω, |Y e ω| ^ 3 ∂P := by
    have h := (hY.comp (fun _ x ↦ |x| ^ 3) fun _ ↦ by fun_prop).integral_finsetProd (E k)
      fun e _ ↦ (by fun_prop : Measurable fun x : ℝ ↦ |x| ^ 3).comp_aemeasurable (hm e)
    simp only [Function.comp_apply] at h
    simp only [← h, abs_mul, mul_pow, abs_prod, ← prod_pow, integral_const_mul]
  simp only [hk]

/-- **Normal approximation of a sum of dependent products.** Let `σ` be a permutation of `n` points
without cycles of length `1` or `2`, and let `Y i` be independent centred variables with unit
variance and `𝔼 |Y i|³ ≤ M`. The law of `n^{-1/2} ∑ i, Y i * Y (σ i)` is at Wasserstein distance at
most `135 M² / √n` from `N(0, 1)`. For the cyclic shift this is a sum of products of neighbours. -/
theorem iIndepFun.wassersteinEDist_map_sum_mul_comp_perm_le [Fintype ι] [Nonempty ι]
    (hY : iIndepFun Y P) (h3 : ∀ i, MemLp (Y i) 3 P) (h1 : ∀ i, ∫ ω, Y i ω ∂P = 0)
    (h2 : ∀ i, ∫ ω, Y i ω ^ 2 ∂P = 1) {M : ℝ} (hM : ∀ i, ∫ ω, |Y i ω| ^ 3 ∂P ≤ M)
    {σ : Equiv.Perm ι} (hσ : ∀ i, σ (σ i) ≠ i) :
    wassersteinEDist 1 (P.map fun ω ↦ (∑ i, Y i ω * Y (σ i) ω) / √(Fintype.card ι))
      (gaussianReal 0 1) ≤ ENNReal.ofReal (135 * M ^ 2 / √(Fintype.card ι)) := by
  classical
  have hσ1 (i : ι) : i ≠ σ i := fun h ↦ hσ i (by rw [← h, ← h])
  have hE : Function.Injective fun i ↦ ({i, σ i} : Finset ι) := by
    intro i j (h : ({i, σ i} : Finset ι) = {j, σ j})
    have hi : i ∈ ({j, σ j} : Finset ι) := h ▸ mem_insert_self i _
    have hj : σ i ∈ ({j, σ j} : Finset ι) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hi hj
    refine hi.resolve_right fun hi ↦ ?_
    rcases hj with hj | hj
    · exact hσ j (by rw [← hi, hj])
    · exact hσ1 j (hi.symm.trans (σ.injective hj)).symm
  have hD (i : ι) : #{j | ¬Disjoint ({i, σ i} : Finset ι) {j, σ j}} ≤ 3 := by
    refine (card_le_card (t := {i, σ i, σ.symm i}) fun j hj ↦ ?_).trans card_le_three
    simp only [mem_filter, disjoint_left, not_forall, not_not, mem_insert, mem_singleton] at hj ⊢
    obtain ⟨-, a, rfl | rfl, rfl | h⟩ := hj
    · exact .inl rfl
    · exact .inr (.inr ((Equiv.eq_symm_apply σ).2 h.symm))
    · exact .inr (.inl rfl)
    · exact .inl (σ.injective h).symm
  have hn : 0 < √(Fintype.card ι : ℝ) := by positivity
  have h := hY.wassersteinEDist_map_sum_mul_finsetProd_le h3 h1 h2 hE (by simp) hD
    (c := fun _ ↦ 1) hn (by simp)
  simp only [one_mul, abs_one, one_pow, prod_pair (hσ1 _)] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hs : ∑ i, (∫ ω, |Y i ω| ^ 3 ∂P) * ∫ ω, |Y (σ i) ω| ^ 3 ∂P ≤
      √(Fintype.card ι) ^ 2 * M ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _), sq M, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i _ ↦ mul_le_mul (hM i) (hM _)
      (integral_nonneg fun ω ↦ by positivity) ((integral_nonneg fun ω ↦ by positivity).trans (hM i))
  calc _ ≤ 5 * ((3 : ℕ) : ℝ) ^ 3 * (√(Fintype.card ι) ^ 2 * M ^ 2) / √(Fintype.card ι) ^ 3 := by
        gcongr
    _ = _ := by
        push_cast
        field_simp
        ring

/-- **The central limit theorem for sums of dependent products.** For each `a` let `σ a` be a
permutation of a finite set without cycles of length `1` or `2`, and let `Y a i` be independent
centred variables with unit variance and `𝔼 |Y a i|³ ≤ M`. If the number `n a` of points tends to
infinity, `(n a)^{-1/2} ∑ i, Y a i * Y a (σ a i)` tends to `N(0, 1)` in distribution. -/
theorem tendstoInDistribution_sum_mul_comp_perm {I : Type*} {l : Filter I} {Ω ι : I → Type*}
    [∀ a, MeasurableSpace (Ω a)] {P : ∀ a, Measure (Ω a)} [∀ a, IsProbabilityMeasure (P a)]
    [∀ a, Fintype (ι a)] {Y : ∀ a, ι a → Ω a → ℝ} (hY : ∀ a, iIndepFun (Y a) (P a))
    (h3 : ∀ a i, MemLp (Y a i) 3 (P a)) (h1 : ∀ a i, ∫ ω, Y a i ω ∂P a = 0)
    (h2 : ∀ a i, ∫ ω, Y a i ω ^ 2 ∂P a = 1) {M : ℝ} (hM : ∀ a i, ∫ ω, |Y a i ω| ^ 3 ∂P a ≤ M)
    {σ : ∀ a, Equiv.Perm (ι a)} (hσ : ∀ᶠ a in l, ∀ i, σ a (σ a i) ≠ i)
    (hn : Tendsto (fun a ↦ Fintype.card (ι a)) l atTop) :
    TendstoInDistribution (fun a ω ↦ (∑ i, Y a i ω * Y a (σ a i) ω) / √(Fintype.card (ι a))) l id
      P (gaussianReal 0 1) where
  forall_aemeasurable a := (Finset.aemeasurable_fun_sum _ fun i _ ↦
    (h3 a i).aestronglyMeasurable.aemeasurable.mul
      (h3 a _).aestronglyMeasurable.aemeasurable).div_const _
  tendsto := by
    refine tendsto_probabilityMeasure_of_tendsto_wassersteinEDist le_rfl ?_
    have hlim : Tendsto (fun a ↦ ENNReal.ofReal (135 * M ^ 2 / √(Fintype.card (ι a)))) l (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hσ, hn.eventually_ge_atTop 1] with a ha hna
    have : Nonempty (ι a) := Fintype.card_pos_iff.1 hna
    simpa using (hY a).wassersteinEDist_map_sum_mul_comp_perm_le (h3 a) (h1 a) (h2 a) (hM a) ha

end ProbabilityTheory
