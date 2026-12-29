/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiCoordinates
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.ReplicaIntegrateOut
public import LeanMachineLearning.ForMathlib.LinearAlgebra.DotProductCentering
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.Moments.Variance

/-!
# Integrating out replicas in products of overlaps

Let replicas `σ¹, …, σⁿ` be independent with a common law `μ` (the product measure
`Measure.pi fun _ => μ`), and let each replica carry an a.e. bounded vector `v σ` of a real Hilbert
space, with mean `b = ∫ v dμ`. Overlaps are the scaled inner products `c ⟪v σˣ, v σᵈ⟫`. If a
function of the replicas does not depend on a coordinate `d`, integrating that replica out is an
exact identity.
The statements with the suffix `_inner` are in this generality; those without it are the special
case of coordinate vectors on a finite space, where the overlap is `N⁻¹ ∑ᵢ σᵢˣ σᵢᵈ`.

The basic identities are:
* in a product of overlaps of disjoint blocks of replicas, every replica that appears nowhere else
  can be replaced by the mean `b` (`integral_pi_mul_prod_overlap_eq`); a block whose two replicas
  appear nowhere else becomes the constant `c ⟪b, b⟫ - q`;
* a factor that is centered in an absent replica integrates to zero.

These are model-free. They are used for the global stage of the overlap central limit theorem
(Talagrand, Theorem 1.10.1, the computation after Eq. (1.328)) and in the Shcherbina–Tirozzi
replica-symmetric accuracy estimates.
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators ENNReal

namespace MeasureTheory

/-- Injectivity of `Sum.elim ca da` as separate disjointness statements. -/
theorem ne_of_sum_elim_injective {V R : Type*} {ca da : V → R}
    (hinj : Function.Injective (Sum.elim ca da : V ⊕ V → R)) :
    (∀ u w, u ≠ w → ca u ≠ ca w) ∧ (∀ u w, u ≠ w → da u ≠ da w) ∧ ∀ u w, ca u ≠ da w :=
  ⟨fun u w h hh => h (Sum.inl_injective (hinj (by simpa using hh))),
    fun u w h hh => h (Sum.inr_injective (hinj (by simpa using hh))),
    fun u w hh => Sum.inl_ne_inr (hinj (a₁ := Sum.inl u) (a₂ := Sum.inr w) (by simpa using hh))⟩

section Inner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Replacing a replica by the mean: `R_{x d} - q` against the mean is `T_x + T`. -/
theorem overlap_mean_eq_inner (c q : ℝ) (u b : H) :
    c * inner ℝ u b - q = c * inner ℝ (u - b) b + (c * inner ℝ b b - q) := by
  rw [inner_sub_left]
  ring

/-- **The T-expansion of an overlap (Eq. (1.246)).** -/
theorem overlap_T_expansion_inner (c q : ℝ) (u w b : H) :
    c * inner ℝ u w - q = c * inner ℝ (u - b) (w - b) + c * inner ℝ (u - b) b +
      c * inner ℝ (w - b) b + (c * inner ℝ b b - q) := by
  simp only [inner_sub_left, inner_sub_right, real_inner_comm b w]
  ring

/-- The overlap `c ⟪f, g⟫ - q` of two bounded vector observables is bounded. -/
theorem memLp_top_const_mul_inner_sub {β : Type*} [MeasurableSpace β] {ν : Measure β}
    (c q : ℝ) {f g : β → H} (hf : MemLp f ∞ ν) (hg : MemLp g ∞ ν) [IsFiniteMeasure ν] :
    MemLp (fun z => c * inner ℝ (f z) (g z) - q) ∞ ν :=
  (((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).memLp_of_bilin ∞ hf hg).const_mul c).sub (memLp_const q)

end Inner

variable {α R H : Type*} [MeasurableSpace α] [Fintype R] [DecidableEq R]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [DecidableEq R] [InnerProductSpace ℝ H] in
/-- A bounded observable of one replica is a bounded observable of the replica family. -/
theorem memLp_top_comp_eval (μ : Measure α) [IsProbabilityMeasure μ] {v : α → H}
    (hv : MemLp v ∞ μ) (x : R) :
    MemLp (fun ρ : R → α => v (ρ x)) ∞ (Measure.pi fun _ : R => μ) :=
  hv.comp_measurePreserving (measurePreserving_eval (fun _ : R => μ) x)

variable [CompleteSpace H]

omit [Fintype R] in
/-- **Averaging one replica of a product of disjoint block overlaps.** The replica `r` lies in at
most one block, so the product is affine in its vector, which the average replaces by the mean. -/
theorem integral_prod_overlap_update (μ : Measure α) [IsProbabilityMeasure μ] {v : α → H}
    (hv : Integrable v μ) {b : H} (hb : ∫ t, v t ∂μ = b) (c q : ℝ) {V : Type*} {ca da : V → R}
    (hinj : Function.Injective (Sum.elim ca da : V ⊕ V → R)) (W : Finset V) (z : R → H) (r : R) :
    ∫ t, ∏ u ∈ W, (c * inner ℝ (Function.update z r (v t) (ca u))
        (Function.update z r (v t) (da u)) - q) ∂μ =
      ∏ u ∈ W, (c * inner ℝ (Function.update z r b (ca u)) (Function.update z r b (da u)) - q) := by
  classical
  obtain ⟨hcc, hdd, hcd⟩ := ne_of_sum_elim_injective hinj
  obtain ⟨k, L, h⟩ : ∃ (k : ℝ) (L : H →L[ℝ] ℝ), ∀ y, ∏ u ∈ W, (c * inner ℝ
      (Function.update z r y (ca u)) (Function.update z r y (da u)) - q) = k + L y := by
    have hconst (U : Finset V) (hU : ∀ u ∈ U, ca u ≠ r ∧ da u ≠ r) (y : H) : ∏ u ∈ U, (c * inner ℝ
        (Function.update z r y (ca u)) (Function.update z r y (da u)) - q) =
        ∏ u ∈ U, (c * inner ℝ (z (ca u)) (z (da u)) - q) := prod_congr rfl fun u hu => by
      rw [Function.update_of_ne (hU u hu).1, Function.update_of_ne (hU u hu).2]
    by_cases hr : ∀ u ∈ W, ca u ≠ r ∧ da u ≠ r
    · exact ⟨_, 0, fun y => by rw [hconst W hr y, zero_apply, add_zero]⟩
    push Not at hr
    obtain ⟨w, hw, hwr⟩ := hr
    have hU : ∀ u ∈ W.erase w, ca u ≠ r ∧ da u ≠ r := fun u hu => by
      have := ne_of_mem_erase hu
      grind
    refine ⟨-q * ∏ u ∈ W.erase w, (c * inner ℝ (z (ca u)) (z (da u)) - q),
      ((∏ u ∈ W.erase w, (c * inner ℝ (z (ca u)) (z (da u)) - q)) * c) •
        innerSL ℝ (z (if ca w = r then da w else ca w)), fun y => ?_⟩
    rw [← mul_prod_erase W _ hw, hconst _ hU]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    by_cases hc : ca w = r
    · have hin : inner ℝ (Function.update z r y (ca w)) (Function.update z r y (da w)) =
          inner ℝ (z (da w)) y := by
        rw [hc, Function.update_self, Function.update_of_ne (hc ▸ (hcd w w).symm),
          real_inner_comm]
      rw [ite_eq_left hc, hin]
      ring
    · rw [ite_eq_right hc, hwr hc, Function.update_self, Function.update_of_ne hc]
      ring
  simp only [h]
  rw [integral_add (integrable_const _) (L.integrable_comp hv), L.integral_comp_comm hv, hb]
  simp

/-- **Integrating out replicas in a product of disjoint block overlaps.** Let the blocks
`{ca u, da u}` be pairwise disjoint and let `Z` not depend on the replicas in `T`. In the average of
`Z` times the product of the block overlaps, the vectors of all replicas in `T` can be replaced by
their mean `b`: the vector `v (ρ r)` becomes `m ρ r`. -/
theorem integral_pi_mul_prod_overlap_eq (μ : Measure α) [IsProbabilityMeasure μ]
    {v : α → H} (hv : MemLp v ∞ μ) {b : H} (hb : ∫ t, v t ∂μ = b) (c q : ℝ)
    {V : Type*} {ca da : V → R} (hinj : Function.Injective (Sum.elim ca da : V ⊕ V → R))
    (W : Finset V) (T : Finset R) (Z : (R → α) → ℝ)
    (hZ : ∀ r ∈ T, ∀ ρ s, Z (Function.update ρ r s) = Z ρ)
    (hZi : Integrable Z (Measure.pi fun _ : R => μ)) {m : (R → α) → R → H}
    (hmT : ∀ ρ, ∀ r ∈ T, m ρ r = b) (hm : ∀ ρ, ∀ r ∉ T, m ρ r = v (ρ r)) :
    ∫ ρ, Z ρ * ∏ u ∈ W, (c * inner ℝ (v (ρ (ca u))) (v (ρ (da u))) - q)
        ∂(Measure.pi fun _ : R => μ) =
      ∫ ρ, Z ρ * ∏ u ∈ W, (c * inner ℝ (m ρ (ca u)) (m ρ (da u)) - q)
        ∂(Measure.pi fun _ : R => μ) := by
  induction T using Finset.induction_on generalizing m with
  | empty => simp only [hm _ _ (notMem_empty _)]
  | insert r T hr ih =>
    rw [ih (fun r' h => hZ r' (mem_insert_of_mem h))
      (m := fun ρ => Function.update (m ρ) r (v (ρ r)))
      (fun ρ r' h => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem h hr), hmT ρ r' (mem_insert_of_mem h)])
      (fun ρ r' h => by
        rcases eq_or_ne r' r with rfl | hne
        · rw [Function.update_self]
        · rw [Function.update_of_ne hne, hm ρ r' (by simp [hne, h])])]
    have hbd r' : MemLp (fun ρ => Function.update (m ρ) r (v (ρ r)) r') ∞
        (Measure.pi fun _ : R => μ) := by
      rcases eq_or_ne r' r with rfl | hne
      · simpa only [Function.update_self] using memLp_top_comp_eval μ hv r'
      simp only [Function.update_of_ne hne]
      by_cases h : r' ∈ insert r T
      · simpa only [hmT _ r' h] using memLp_const b
      · simpa only [hm _ r' h] using memLp_top_comp_eval μ hv r'
    have hprod := MemLp.fun_prod (s := W) (p := fun _ => ∞) fun u _ =>
      memLp_top_const_mul_inner_sub c q (hbd (ca u)) (hbd (da u))
    simp only [ENNReal.inv_top, sum_const_zero, ENNReal.inv_zero] at hprod
    refine (integral_pi_integrate_out_coordinate (fun _ => μ) r (fun ρ t => Z ρ * ∏ u ∈ W,
      (c * inner ℝ (Function.update (m ρ) r (v t) (ca u))
        (Function.update (m ρ) r (v t) (da u)) - q)) (fun ρ s t => ?_)
      (hZi.mul_of_top_left hprod)).trans (integral_congr_ae (ae_of_all _ fun ρ => ?_))
    · have h : Function.update (m (Function.update ρ r s)) r (v t) =
          Function.update (m ρ) r (v t) := by
        ext1 r'
        rcases eq_or_ne r' r with rfl | hne
        · simp only [Function.update_self]
        simp only [Function.update_of_ne hne]
        by_cases h : r' ∈ insert r T
        · rw [hmT _ r' h, hmT _ r' h]
        · rw [hm _ r' h, hm _ r' h, Function.update_of_ne hne]
      rw [hZ r (mem_insert_self r T), h]
    · beta_reduce
      rw [integral_const_mul, integral_prod_overlap_update μ (hv.integrable le_top) hb c q hinj,
        ← hmT ρ r (mem_insert_self r T), Function.update_eq_self]

omit [DecidableEq R] in
/-- Independent replicas have mean overlap equal to the squared norm of their mean vector,
assuming only integrability of the vector observable. -/
theorem integral_pi_overlap_eq_mean_sq_inner (μ : Measure α) [IsProbabilityMeasure μ]
    {v : α → H} (hv : Integrable v μ) {b : H} (hb : ∫ t, v t ∂μ = b) (c : ℝ) {x y : R}
    (hxy : x ≠ y) :
    (∫ ρ, c * inner ℝ (v (ρ x)) (v (ρ y)) ∂(Measure.pi fun _ : R => μ)) =
      c * inner ℝ b b := by
  have hi : Integrable (fun p : α × α => inner ℝ (v p.1) (v p.2)) (μ.prod μ) :=
    hv.op_fst_snd (by fun_prop) ⟨1, fun x y => by
      simpa only [one_mul, Real.norm_eq_abs] using abs_real_inner_le_norm x y⟩ hv
  calc
    _ = ∫ p : α × α, c * inner ℝ (v p.1) (v p.2) ∂(μ.prod μ) :=
      integral_pi_pair_eq_prod (fun _ => μ) hxy
        (fun a b => c * inner ℝ (v a) (v b)) (hi.const_mul c).aestronglyMeasurable
    _ = c * inner ℝ b b := by
      rw [integral_const_mul, ← hb]
      exact congrArg (c * ·) (integral_prod_bilin (innerSL ℝ) hv hv)

omit [DecidableEq R] in
/-- **Talagrand (1.295).** Subtracting the Gibbs mean overlap leaves the centered pair
and the two single-replica terms, with no global term. This identity is model independent. -/
theorem integral_pi_overlap_centered_decomp_inner (μ : Measure α) [IsProbabilityMeasure μ]
    {v : α → H} (hv : Integrable v μ) {b : H} (hb : ∫ t, v t ∂μ = b) (c : ℝ) {r s : R}
    (hrs : r ≠ s) (x y : R) (ρ : R → α) :
    c * inner ℝ (v (ρ x)) (v (ρ y)) -
        (∫ τ, c * inner ℝ (v (τ r)) (v (τ s)) ∂(Measure.pi fun _ : R => μ)) =
      c * inner ℝ (v (ρ x) - b) (v (ρ y) - b) + c * inner ℝ (v (ρ x) - b) b +
        c * inner ℝ (v (ρ y) - b) b := by
  rw [integral_pi_overlap_eq_mean_sq_inner μ hv hb c hrs]
  have h := overlap_T_expansion_inner c (c * inner ℝ b b) (v (ρ x)) (v (ρ y)) b
  linarith

/-- **A factor centered in an absent replica integrates to zero.** -/
theorem integral_pi_centered_replica_inner (μ : Measure α) [IsProbabilityMeasure μ]
    {v : α → H} (hv : MemLp v ∞ μ) {b : H} (hb : ∫ t, v t ∂μ = b) (c : ℝ) (d : R)
    (Z : (R → α) → ℝ) (hZ : ∀ ρ s, Z (Function.update ρ d s) = Z ρ)
    (hZi : Integrable Z (Measure.pi fun _ : R => μ))
    (w : (R → α) → H) (hw : ∀ ρ s, w (Function.update ρ d s) = w ρ)
    (hwm : MemLp w ∞ (Measure.pi fun _ : R => μ)) :
    ∫ ρ, Z ρ * (c * inner ℝ (w ρ) (v (ρ d) - b)) ∂(Measure.pi fun _ : R => μ) = 0 := by
  have hvi : Integrable v μ := hv.integrable le_top
  have hs : MemLp (fun ρ : R → α => v (ρ d) - b) ∞ (Measure.pi fun _ : R => μ) :=
    (memLp_top_comp_eval μ hv d).sub (memLp_const b)
  have hg : MemLp (fun ρ => c * inner ℝ (w ρ) (v (ρ d) - b)) ∞
      (Measure.pi fun _ : R => μ) := by
    have h := memLp_top_const_mul_inner_sub c 0 hwm hs
    simp only [sub_zero] at h
    exact h
  have h := integral_pi_integrate_out_coordinate (fun _ => μ) d
    (fun ρ t => Z ρ * (c * inner ℝ (w ρ) (v t - b))) (fun ρ s t => by
      simp only [hZ, hw]) (hZi.mul_of_top_left hg)
  rw [h]
  have h0 : ∀ ρ : R → α, ∫ t, Z ρ * (c * inner ℝ (w ρ) (v t - b)) ∂μ = 0 := fun ρ => by
    have hs : Integrable (fun t => v t - b) μ := hvi.sub (integrable_const b)
    have hmean : ∫ t, (v t - b) ∂μ = 0 := by
      rw [integral_sub hvi (integrable_const b), hb]
      simp
    rw [integral_const_mul, integral_const_mul, integral_inner hs, hmean]
    simp
  simp_rw [h0]
  simp only [integral_zero]

/-- **Integrating out a family of untouched blocks.** Let `ov ρ x y = c ⟪v(ρ x), v(ρ y)⟫ - q` and
let the blocks `{ca u, da u}` be pairwise disjoint. If `Z` does not depend on the replicas of the
blocks in `W`, the product of the block overlaps over `W` contributes `Tg ^ card W`. -/
theorem integral_pi_prod_overlap_blocks_inner (μ : Measure α) [IsProbabilityMeasure μ]
    {v : α → H} (hv : MemLp v ∞ μ) {b : H} (hb : ∫ t, v t ∂μ = b) (c q : ℝ)
    (ov : (R → α) → R → R → ℝ)
    (hov : ∀ ρ x y, ov ρ x y = c * inner ℝ (v (ρ x)) (v (ρ y)) - q)
    (Tg : ℝ) (hTg : Tg = c * inner ℝ b b - q)
    {V : Type*} (ca da : V → R) (hinj : Function.Injective (Sum.elim ca da : V ⊕ V → R))
    (W : Finset V) (Z : (R → α) → ℝ)
    (hZc : ∀ u ∈ W, ∀ ρ s, Z (Function.update ρ (ca u) s) = Z ρ)
    (hZd : ∀ u ∈ W, ∀ ρ s, Z (Function.update ρ (da u) s) = Z ρ)
    (hZi : Integrable Z (Measure.pi fun _ : R => μ)) :
    ∫ ρ, Z ρ * ∏ u ∈ W, ov ρ (ca u) (da u) ∂(Measure.pi fun _ : R => μ) =
      (∫ ρ, Z ρ ∂(Measure.pi fun _ : R => μ)) * Tg ^ W.card := by
  simp only [hov]
  rw [integral_pi_mul_prod_overlap_eq μ hv hb c q hinj W (W.image ca ∪ W.image da) Z
    (fun r hr => by
      simp only [mem_union, mem_image] at hr
      rcases hr with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      exacts [hZc u hu, hZd u hu]) hZi
    (m := fun ρ r => if r ∈ W.image ca ∪ W.image da then b else v (ρ r))
    (fun ρ r hr => ite_eq_left hr) (fun ρ r hr => ite_eq_right hr), ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun ρ => congrArg (Z ρ * ·)
    (prod_eq_pow_card fun u hu => ?_))
  rw [ite_eq_left (mem_union_left _ (mem_image_of_mem ca hu)),
    ite_eq_left (mem_union_right _ (mem_image_of_mem da hu)), hTg]

/-- **A factor that is linear and centred in one replica has mean zero.** Let `A y` be the
single-replica variable and `P x y` the doubly centred pair variable. If `Z` does not depend on the
replica `y`, then `Z A_y` and `Z P_{xy}` have mean zero. -/
theorem integral_pi_mul_centered_overlap_inner (μ : Measure α) [IsProbabilityMeasure μ]
    {v : α → H} (hv : MemLp v ∞ μ) {b : H} (hb : ∫ t, v t ∂μ = b) (c : ℝ)
    (A : R → (R → α) → ℝ) (hA : ∀ x ρ, A x ρ = c * inner ℝ (v (ρ x) - b) b)
    (P : R → R → (R → α) → ℝ)
    (hP : ∀ x y ρ, P x y ρ = c * inner ℝ (v (ρ x) - b) (v (ρ y) - b))
    {x y : R} (hxy : x ≠ y) (Z : (R → α) → ℝ) (hZi : Integrable Z (Measure.pi fun _ : R => μ))
    (hZ : ∀ ρ s, Z (Function.update ρ y s) = Z ρ) :
    ∫ ρ, Z ρ * A y ρ ∂(Measure.pi fun _ : R => μ) = 0 ∧
      ∫ ρ, Z ρ * P x y ρ ∂(Measure.pi fun _ : R => μ) = 0 := by
  simp only [hA, hP, real_inner_comm b]
  exact ⟨integral_pi_centered_replica_inner μ hv hb c y Z hZ hZi _ (fun _ _ => rfl) (memLp_const b),
    integral_pi_centered_replica_inner μ hv hb c y Z hZ hZi _
      (fun ρ s => by rw [Function.update_of_ne hxy])
      ((memLp_top_comp_eval μ hv x).sub (memLp_const b))⟩

omit [DecidableEq R] in
/-- **A centred overlap against a polynomial in the variables of its two replicas.** Here `A x`,
`A y` are the single-replica variables, `P x y` is the doubly centred pair variable, and
`R_{xy} - q = P + A_x + A_y + Tg`. Every product in which a replica enters exactly once and centred
has mean zero; what is left are the second moments and the mixed moment of `P A_x A_y`. -/
theorem integral_pi_overlap_mul_two_replica_inner (μ : Measure α) [IsProbabilityMeasure μ]
    {v : α → H} (hv : MemLp v ∞ μ) {b : H} (hb : ∫ t, v t ∂μ = b) (c q : ℝ)
    (ov : (R → α) → R → R → ℝ)
    (hov : ∀ ρ x y, ov ρ x y = c * inner ℝ (v (ρ x)) (v (ρ y)) - q)
    (Tg : ℝ) (hTg : Tg = c * inner ℝ b b - q)
    (A : R → (R → α) → ℝ) (hA : ∀ x ρ, A x ρ = c * inner ℝ (v (ρ x) - b) b)
    (P : R → R → (R → α) → ℝ)
    (hP : ∀ x y ρ, P x y ρ = c * inner ℝ (v (ρ x) - b) (v (ρ y) - b))
    {x y : R} (hxy : x ≠ y) (k a₁ a₂ p a₃ : ℝ) :
    ∫ ρ, ov ρ x y * (k + a₁ * A x ρ + a₂ * A y ρ + p * P x y ρ + a₃ * (A x ρ * A y ρ))
        ∂(Measure.pi fun _ : R => μ) =
      k * Tg + a₁ * ∫ ρ, A x ρ ^ 2 ∂(Measure.pi fun _ : R => μ) +
        a₂ * ∫ ρ, A y ρ ^ 2 ∂(Measure.pi fun _ : R => μ) +
        p * ∫ ρ, P x y ρ ^ 2 ∂(Measure.pi fun _ : R => μ) +
        a₃ * ∫ ρ, P x y ρ * A x ρ * A y ρ ∂(Measure.pi fun _ : R => μ) := by
  classical
  have hw z : MemLp (fun ρ : R → α => v (ρ z) - b) ∞ (Measure.pi fun _ : R => μ) :=
    (memLp_top_comp_eval μ hv z).sub (memLp_const b)
  have hAm z : MemLp (A z) ∞ (Measure.pi fun _ : R => μ) := by
    simpa only [sub_zero, ← hA] using memLp_top_const_mul_inner_sub c 0 (hw z) (memLp_const b)
  have hPm : MemLp (P x y) ∞ (Measure.pi fun _ : R => μ) := by
    simpa only [sub_zero, ← hP] using memLp_top_const_mul_inner_sub c 0 (hw x) (hw y)
  have hAu {z z'} (h : z ≠ z') ρ s : A z (Function.update ρ z' s) = A z ρ := by
    rw [hA, hA, Function.update_of_ne h]
  have e {z z'} (h : z ≠ z') := integral_pi_mul_centered_overlap_inner μ hv hb c A hA P hP h
  have hZ₁ : MemLp (fun ρ => k + p * Tg + (a₁ + p) * A x ρ) ∞ (Measure.pi fun _ : R => μ) :=
    (memLp_const _).add ((hAm x).const_mul _)
  have hZ₂ : MemLp (fun ρ => k + a₂ * Tg + (a₁ + a₂ + a₃ * Tg) * A x ρ +
      a₃ * (A x ρ * A x ρ)) ∞ (Measure.pi fun _ : R => μ) :=
    ((memLp_const _).add ((hAm x).const_mul _)).add (((hAm x).fun_mul (hAm x)).const_mul _)
  have hZ₃ : MemLp (fun ρ => (a₂ + p) * A y ρ) ∞ (Measure.pi fun _ : R => μ) :=
    (hAm y).const_mul _
  have hZ₄ : MemLp (fun ρ => k + a₁ * Tg + a₃ * (A y ρ * A y ρ)) ∞ (Measure.pi fun _ : R => μ) :=
    (memLp_const _).add (((hAm y).fun_mul (hAm y)).const_mul _)
  have hP' ρ : P y x ρ = P x y ρ := by rw [hP, hP, real_inner_comm]
  have key ρ : ov ρ x y * (k + a₁ * A x ρ + a₂ * A y ρ + p * P x y ρ + a₃ * (A x ρ * A y ρ)) =
      k * Tg + a₁ * (A x ρ * A x ρ) + a₂ * (A y ρ * A y ρ) + p * (P x y ρ * P x y ρ) +
        a₃ * (P x y ρ * A x ρ * A y ρ) + (k + p * Tg + (a₁ + p) * A x ρ) * P x y ρ +
        (k + a₂ * Tg + (a₁ + a₂ + a₃ * Tg) * A x ρ + a₃ * (A x ρ * A x ρ)) * A y ρ +
        (a₂ + p) * A y ρ * P x y ρ + (k + a₁ * Tg + a₃ * (A y ρ * A y ρ)) * A x ρ := by
    have h := overlap_T_expansion_inner c q (v (ρ x)) (v (ρ y)) b
    simp only [← hTg, ← hP, ← hA] at h
    rw [hov, h]
    ring
  simp only [key, pow_two]
  have hi {f : (R → α) → ℝ} (hf : MemLp f ∞ (Measure.pi fun _ : R => μ)) :
      Integrable f (Measure.pi fun _ : R => μ) := hf.integrable le_top
  have h₁ := hi ((hAm x).fun_mul (hAm x))
  have h₂ := hi ((hAm y).fun_mul (hAm y))
  have h₃ := hi (hPm.fun_mul hPm)
  have h₄ := hi ((hPm.fun_mul (r := ∞) (hAm x)).fun_mul (hAm y))
  have h₅ := hi (hZ₁.fun_mul hPm)
  have h₆ := hi (hZ₂.fun_mul (hAm y))
  have h₇ := hi (hZ₃.fun_mul hPm)
  have h₈ := hi (hZ₄.fun_mul (hAm x))
  iterate 8 rw [integral_add (by fun_prop) (by fun_prop)]
  rw [(e hxy _ (hi hZ₁) fun ρ s => by simp only [hAu hxy]).2,
    (e hxy _ (hi hZ₂) fun ρ s => by simp only [hAu hxy]).1,
    (e hxy.symm _ (hi hZ₄) fun ρ s => by simp only [hAu hxy.symm]).1]
  have e₃ := (e hxy.symm _ (hi hZ₃) fun ρ s => by simp only [hAu hxy.symm]).2
  simp only [hP'] at e₃
  rw [e₃]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul, add_zero]

omit [Fintype R] [DecidableEq R] [CompleteSpace H] in
/-- If all replicas except `x` and `y` are at the mean `b`, then the factors of the blocks which do
not contain `x` or `y` are equal to `Tg = c ⟪b, b⟫ - q`. -/
private theorem prod_overlap_eq_prod_mul_pow {c q : ℝ} {b : H} {V : Type*} [Fintype V]
    {ca da : V → R} {x y : R} {z : R → H} (hz : ∀ r, r ≠ x → r ≠ y → z r = b)
    {Tg : ℝ} (hTg : Tg = c * inner ℝ b b - q) (U : Finset V)
    (hU : ∀ u ∉ U, (x ≠ ca u ∧ x ≠ da u) ∧ y ≠ ca u ∧ y ≠ da u) :
    ∏ u, (c * inner ℝ (z (ca u)) (z (da u)) - q) =
      (∏ u ∈ U, (c * inner ℝ (z (ca u)) (z (da u)) - q)) * Tg ^ (Fintype.card V - U.card) := by
  classical
  rw [← prod_mul_prod_compl U, ← card_compl]
  refine congrArg (_ * ·) (prod_eq_pow_card fun u hu => ?_)
  have h := hU u (mem_compl.1 hu)
  rw [hz _ h.1.1.symm h.2.1.symm, hz _ h.1.2.symm h.2.2.symm, hTg]

omit [Fintype R] [DecidableEq R] [CompleteSpace H] in
/-- The product of the block overlaps after all replicas except `x` and `y` have been replaced by
the mean `b`, as a polynomial in the variables of `x` and `y`. The numbers `t` and `s` are the
indicators of the replicas in a block and of the blocks. -/
theorem prod_overlap_blocks_eq_two_replica (c q : ℝ) (b : H) {V : Type*} [Fintype V] {ca da : V → R}
    (hinj : Function.Injective (Sum.elim ca da : V ⊕ V → R)) {x y : R} (hxy : x ≠ y)
    (z : R → H) (hz : ∀ r, r ≠ x → r ≠ y → z r = b)
    (t : R → ℝ) (ht1 : ∀ u, t (ca u) = 1 ∧ t (da u) = 1)
    (ht0 : ∀ z, (∀ u, z ≠ ca u ∧ z ≠ da u) → t z = 0)
    (s : R → R → ℝ) (hs1 : ∀ u, s (ca u) (da u) = 1 ∧ s (da u) (ca u) = 1)
    (hs0 : ∀ z z', (∀ u, ¬(z = ca u ∧ z' = da u) ∧ ¬(z = da u ∧ z' = ca u)) → s z z' = 0)
    {Tg A₁ A₂ P : ℝ} (hTg : Tg = c * inner ℝ b b - q) (hA₁ : A₁ = c * inner ℝ (z x - b) b)
    (hA₂ : A₂ = c * inner ℝ (z y - b) b) (hP : P = c * inner ℝ (z x - b) (z y - b)) :
    ∏ u, (c * inner ℝ (z (ca u)) (z (da u)) - q) =
      Tg ^ Fintype.card V + t x * Tg ^ (Fintype.card V - 1) * A₁ +
        t y * Tg ^ (Fintype.card V - 1) * A₂ + s x y * Tg ^ (Fintype.card V - 1) * P +
        (t x * t y - s x y) * Tg ^ (Fintype.card V - 2) * (A₁ * A₂) := by
  classical
  subst hA₁ hA₂ hP
  obtain ⟨hcc, hdd, hcd⟩ := ne_of_sum_elim_injective hinj
  have hrest := prod_overlap_eq_prod_mul_pow (ca := ca) (da := da) hz hTg
  have hone (u : V) := hrest {u}
  simp only [prod_singleton, card_singleton] at hone
  have hpow (u : V) := (pow_sub_one_mul (Fintype.card_pos_iff.2 ⟨u⟩).ne' Tg).symm
  by_cases hs : ∃ u, (x = ca u ∧ y = da u) ∨ (x = da u ∧ y = ca u)
  · obtain ⟨u, hu⟩ := hs
    have h1 : t x = 1 ∧ t y = 1 ∧ s x y = 1 ∧
        c * inner ℝ (z (ca u)) (z (da u)) - q = c * inner ℝ (z x - b) (z y - b) +
          c * inner ℝ (z x - b) b + c * inner ℝ (z y - b) b + Tg := by
      rw [hTg, ← overlap_T_expansion_inner]
      rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ht1, hs1, real_inner_comm]
    obtain ⟨ex, ey, exy, eu⟩ := h1
    simp only [hone u (by grind), ex, ey, exy, eu]
    rw [hpow u]
    ring
  have hp r u (hr : r = x ∨ r = y) (h : r = ca u ∨ r = da u) :
      t r = 1 ∧ c * inner ℝ (z (ca u)) (z (da u)) - q = c * inner ℝ (z r - b) b + Tg := by
    rcases h with rfl | rfl
    exacts [⟨(ht1 u).1, by rw [hz (da u) (by grind) (by grind), overlap_mean_eq_inner, hTg]⟩,
      ⟨(ht1 u).2, by
        rw [hz (ca u) (by grind) (by grind), real_inner_comm, overlap_mean_eq_inner, hTg]⟩]
  have hx u := hp x u (.inl rfl)
  have hy u := hp y u (.inr rfl)
  rw [hs0 x y fun u => not_or.1 fun h => hs ⟨u, h⟩]
  by_cases hx' : ∀ u, x ≠ ca u ∧ x ≠ da u <;> by_cases hy' : ∀ u, y ≠ ca u ∧ y ≠ da u
  · rw [hrest ∅ fun u _ => ⟨hx' u, hy' u⟩, ht0 x hx', ht0 y hy']
    simp
  all_goals simp only [not_forall, not_and_or, not_not] at hx' hy'
  · obtain ⟨u, hu⟩ := hy'
    obtain ⟨ey, eu⟩ := hy u hu
    simp only [hone u (by grind), ey, eu, ht0 x hx']
    rw [hpow u]
    ring
  · obtain ⟨u, hu⟩ := hx'
    obtain ⟨ex, eu⟩ := hx u hu
    simp only [hone u (by grind), ex, eu, ht0 y hy']
    rw [hpow u]
    ring
  · obtain ⟨⟨u, hu⟩, w, hw⟩ := And.intro hx' hy'
    have huw : u ≠ w := by grind
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Fintype.one_lt_card_iff.2 ⟨u, w, huw⟩)
    have hpair := hrest {u, w} (by grind)
    rw [prod_pair huw, card_pair huw] at hpair
    obtain ⟨ex, eu⟩ := hx u hu
    obtain ⟨ey, ew⟩ := hy w hw
    simp only [hpair, ex, eu, ey, ew, hm, Nat.add_sub_cancel, Nat.add_succ_sub_one]
    ring

omit [DecidableEq R] in
/-- **A centred overlap against a product of disjoint blocks.** Let `t` be the indicator of the
replicas that lie in one of the blocks `{ca u, da u}`, and `s` the indicator of the blocks, as a
function of two replicas. With `m` blocks, the average of the overlap of `x ≠ y` times the product
of the block overlaps is a combination of `T ^ (m + 1)`, of the second moments of `T_x`, `T_y` and
`T_{xy}`, and of the mixed moment of `T_{xy} T_x T_y`. -/
theorem integral_pi_overlap_blocks_inner (μ : Measure α) [IsProbabilityMeasure μ]
    {v : α → H} (hv : MemLp v ∞ μ) {b : H} (hb : ∫ t, v t ∂μ = b) (c q : ℝ)
    (ov : (R → α) → R → R → ℝ)
    (hov : ∀ ρ x y, ov ρ x y = c * inner ℝ (v (ρ x)) (v (ρ y)) - q)
    (Tg : ℝ) (hTg : Tg = c * inner ℝ b b - q)
    (A : R → (R → α) → ℝ) (hA : ∀ x ρ, A x ρ = c * inner ℝ (v (ρ x) - b) b)
    (P : R → R → (R → α) → ℝ)
    (hP : ∀ x y ρ, P x y ρ = c * inner ℝ (v (ρ x) - b) (v (ρ y) - b))
    {V : Type*} [Fintype V] (ca da : V → R)
    (hinj : Function.Injective (Sum.elim ca da : V ⊕ V → R)) {x y : R} (hxy : x ≠ y)
    (t : R → ℝ) (ht1 : ∀ u, t (ca u) = 1 ∧ t (da u) = 1)
    (ht0 : ∀ z, (∀ u, z ≠ ca u ∧ z ≠ da u) → t z = 0)
    (s : R → R → ℝ) (hs1 : ∀ u, s (ca u) (da u) = 1 ∧ s (da u) (ca u) = 1)
    (hs0 : ∀ z z', (∀ u, ¬(z = ca u ∧ z' = da u) ∧ ¬(z = da u ∧ z' = ca u)) → s z z' = 0) :
    ∫ ρ, ov ρ x y * ∏ u, ov ρ (ca u) (da u) ∂(Measure.pi fun _ : R => μ) =
      Tg ^ (Fintype.card V + 1) +
        t x * (Tg ^ (Fintype.card V - 1) * ∫ ρ, A x ρ ^ 2 ∂(Measure.pi fun _ : R => μ)) +
        t y * (Tg ^ (Fintype.card V - 1) * ∫ ρ, A y ρ ^ 2 ∂(Measure.pi fun _ : R => μ)) +
        s x y * (Tg ^ (Fintype.card V - 1) * ∫ ρ, P x y ρ ^ 2 ∂(Measure.pi fun _ : R => μ)) +
        (t x * t y - s x y) * (Tg ^ (Fintype.card V - 2) *
          ∫ ρ, P x y ρ * A x ρ * A y ρ ∂(Measure.pi fun _ : R => μ)) := by
  classical
  have hovi : Integrable (fun ρ => ov ρ x y) (Measure.pi fun _ : R => μ) := by
    simp only [hov]
    exact (memLp_top_const_mul_inner_sub c q (memLp_top_comp_eval μ hv x)
      (memLp_top_comp_eval μ hv y)).integrable le_top
  have h := integral_pi_mul_prod_overlap_eq μ hv hb c q hinj univ (univ \ {x, y})
    (fun ρ => ov ρ x y) (fun r hr ρ a => by
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hr
      rw [hov, hov, Function.update_of_ne (Ne.symm hr.1), Function.update_of_ne (Ne.symm hr.2)])
    hovi
    (m := fun ρ r => if r ∈ univ \ {x, y} then b else v (ρ r))
    (fun ρ r hr => ite_eq_left hr) (fun ρ r hr => ite_eq_right hr)
  simp only [← hov] at h
  rw [h]
  have hx : x ∉ univ \ {x, y} := by simp
  have hy : y ∉ univ \ {x, y} := by simp
  refine (integral_congr_ae (ae_of_all _ fun ρ => congrArg (ov ρ x y * ·)
    (prod_overlap_blocks_eq_two_replica (A₁ := A x ρ) (A₂ := A y ρ) (P := P x y ρ) c q b hinj hxy
      (fun r => if r ∈ univ \ {x, y} then b else v (ρ r))
      (fun r hx hy => ite_eq_left (by simp [hx, hy])) t ht1 ht0 s hs1 hs0 hTg
      (by rw [ite_eq_right hx, hA]) (by rw [ite_eq_right hy, hA])
      (by rw [ite_eq_right hx, ite_eq_right hy, hP])))).trans ?_
  rw [integral_pi_overlap_mul_two_replica_inner μ hv hb c q ov hov Tg hTg A hA P hP hxy]
  ring

/-! ### Coordinates on a finite space -/

section Coordinates

variable {I : Type*} [Fintype I]

/-- The inner product of two coordinate vectors is the sum of the products of coordinates. -/
theorem inner_toLp_two_eq_sum (a c : I → ℝ) :
    inner ℝ (WithLp.toLp 2 a) (WithLp.toLp 2 c) = ∑ i, a i * c i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

variable {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] [Finite β]

/-- The mean of coordinate vectors on a finite space is computed coordinate by coordinate. -/
theorem integral_toLp_two_eq_of_finite (μ : Measure β) [IsFiniteMeasure μ] (v : β → I → ℝ)
    {b : I → ℝ} (hb : ∀ i, ∫ t, v t i ∂μ = b i) :
    ∫ t, WithLp.toLp 2 (v t) ∂μ = WithLp.toLp 2 b := by
  ext i
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (Integrable.of_finite (μ := μ) (f := fun t => WithLp.toLp 2 (v t)))
  exact h.symm.trans (hb i)

omit [DecidableEq R] in
/-- **Talagrand (1.295)** for coordinate vectors on a finite space. -/
theorem integral_pi_overlap_centered_decomp (μ : Measure β) [IsProbabilityMeasure μ]
    (v : β → I → ℝ) (b : I → ℝ) (hb : ∀ i, ∫ t, v t i ∂μ = b i)
    (c : ℝ) {r s : R} (hrs : r ≠ s) (x y : R) (ρ : R → β) :
    (c * ∑ i, v (ρ x) i * v (ρ y) i) -
        (∫ τ, c * ∑ i, v (τ r) i * v (τ s) i ∂(Measure.pi fun _ : R => μ)) =
      (c * ∑ i, (v (ρ x) i - b i) * (v (ρ y) i - b i)) +
        (c * ∑ i, (v (ρ x) i - b i) * b i) +
        (c * ∑ i, (v (ρ y) i - b i) * b i) := by
  have h := integral_pi_overlap_centered_decomp_inner μ
    (v := fun t => WithLp.toLp 2 (v t)) Integrable.of_finite
    (integral_toLp_two_eq_of_finite μ v hb) c hrs x y ρ
  simpa only [← WithLp.toLp_sub, inner_toLp_two_eq_sum, Pi.sub_apply] using h

/-- **Integrating out a family of untouched blocks**, for coordinate vectors on a finite
space. -/
theorem integral_pi_prod_overlap_blocks (μ : Measure β) [IsProbabilityMeasure μ]
    (v : β → I → ℝ) (b : I → ℝ) (hb : ∀ i, ∫ t, v t i ∂μ = b i) (c q : ℝ)
    (ov : (R → β) → R → R → ℝ) (hov : ∀ ρ x y, ov ρ x y = (c * ∑ i, v (ρ x) i * v (ρ y) i) - q)
    (Tg : ℝ) (hTg : Tg = (c * ∑ i, b i * b i) - q)
    {V : Type*} (ca da : V → R) (hinj : Function.Injective (Sum.elim ca da : V ⊕ V → R))
    (W : Finset V) (Z : (R → β) → ℝ)
    (hZc : ∀ u ∈ W, ∀ ρ s, Z (Function.update ρ (ca u) s) = Z ρ)
    (hZd : ∀ u ∈ W, ∀ ρ s, Z (Function.update ρ (da u) s) = Z ρ) :
    ∫ ρ, Z ρ * ∏ u ∈ W, ov ρ (ca u) (da u) ∂(Measure.pi fun _ : R => μ) =
      (∫ ρ, Z ρ ∂(Measure.pi fun _ : R => μ)) * Tg ^ W.card :=
  integral_pi_prod_overlap_blocks_inner μ (v := fun t => WithLp.toLp 2 (v t)) MemLp.of_discrete
    (integral_toLp_two_eq_of_finite μ v hb) c q ov
    (fun ρ x y => by rw [hov, inner_toLp_two_eq_sum]) Tg (by rw [hTg, inner_toLp_two_eq_sum])
    ca da hinj W Z hZc hZd Integrable.of_finite

omit [DecidableEq R] in
/-- **A centred overlap against a product of disjoint blocks**, for coordinate vectors on a finite
space; see `integral_pi_overlap_blocks_inner`. -/
theorem integral_pi_overlap_blocks (μ : Measure β) [IsProbabilityMeasure μ]
    (v : β → I → ℝ) (b : I → ℝ) (hb : ∀ i, ∫ t, v t i ∂μ = b i) (c q : ℝ)
    (ov : (R → β) → R → R → ℝ)
    (hov : ∀ ρ x y, ov ρ x y = (c * ∑ i, v (ρ x) i * v (ρ y) i) - q)
    (Tg : ℝ) (hTg : Tg = (c * ∑ i, b i * b i) - q)
    (A : R → (R → β) → ℝ) (hA : ∀ x ρ, A x ρ = c * ∑ i, (v (ρ x) i - b i) * b i)
    (P : R → R → (R → β) → ℝ)
    (hP : ∀ x y ρ, P x y ρ = c * ∑ i, (v (ρ x) i - b i) * (v (ρ y) i - b i))
    {V : Type*} [Fintype V] (ca da : V → R)
    (hinj : Function.Injective (Sum.elim ca da : V ⊕ V → R)) {x y : R} (hxy : x ≠ y)
    (t : R → ℝ) (ht1 : ∀ u, t (ca u) = 1 ∧ t (da u) = 1)
    (ht0 : ∀ z, (∀ u, z ≠ ca u ∧ z ≠ da u) → t z = 0)
    (s : R → R → ℝ) (hs1 : ∀ u, s (ca u) (da u) = 1 ∧ s (da u) (ca u) = 1)
    (hs0 : ∀ z z', (∀ u, ¬(z = ca u ∧ z' = da u) ∧ ¬(z = da u ∧ z' = ca u)) → s z z' = 0) :
    ∫ ρ, ov ρ x y * ∏ u, ov ρ (ca u) (da u) ∂(Measure.pi fun _ : R => μ) =
      Tg ^ (Fintype.card V + 1) +
        t x * (Tg ^ (Fintype.card V - 1) * ∫ ρ, A x ρ ^ 2 ∂(Measure.pi fun _ : R => μ)) +
        t y * (Tg ^ (Fintype.card V - 1) * ∫ ρ, A y ρ ^ 2 ∂(Measure.pi fun _ : R => μ)) +
        s x y * (Tg ^ (Fintype.card V - 1) * ∫ ρ, P x y ρ ^ 2 ∂(Measure.pi fun _ : R => μ)) +
        (t x * t y - s x y) * (Tg ^ (Fintype.card V - 2) *
          ∫ ρ, P x y ρ * A x ρ * A y ρ ∂(Measure.pi fun _ : R => μ)) :=
  integral_pi_overlap_blocks_inner μ (v := fun t => WithLp.toLp 2 (v t))
    MemLp.of_discrete (integral_toLp_two_eq_of_finite μ v hb) c q ov
    (fun ρ x y => by rw [hov, inner_toLp_two_eq_sum]) Tg (by rw [hTg, inner_toLp_two_eq_sum]) A
    (fun x ρ => by
      rw [hA, ← WithLp.toLp_sub, inner_toLp_two_eq_sum]; simp only [Pi.sub_apply]) P
    (fun x y ρ => by
      rw [hP, ← WithLp.toLp_sub, ← WithLp.toLp_sub, inner_toLp_two_eq_sum]
      simp only [Pi.sub_apply]) ca da hinj hxy t ht1 ht0 s hs1 hs0

end Coordinates

end MeasureTheory
