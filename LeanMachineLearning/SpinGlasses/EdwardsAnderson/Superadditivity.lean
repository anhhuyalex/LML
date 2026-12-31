/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.PiProdMarginal
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogPartitionMonotone
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogPartitionUniversality
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.SpinGlasses.EdwardsAnderson.FreeEnergy

/-!
# Superadditivity of the pressure of the Edwards–Anderson model

Let the couplings be independent with a common law of mean zero. Then a further edge can only
decrease the free energy. More generally, let `G` contain disjoint copies of the graphs `H i`. If
the edges between different copies and the remaining edges are removed, then the total free energy
`|V| F_G` does not decrease. The proof is Jensen's inequality for the removed couplings. No other
condition on the law of the couplings is needed.

## Main results

* `SpinGlasses.card_mul_edwardsAndersonFreeEnergy_le_sum`: the inequality for disjoint copies.
* `SpinGlasses.edwardsAndersonFreeEnergy_anti`: the free energy decreases in the set of edges.
* `SpinGlasses.edwardsAndersonFreeEnergy_le_add_of_le`: removing edges decreases the free energy by
  at most a constant times the proportion of the removed edges, or increases it.
* `SpinGlasses.edwardsAndersonFreeEnergy_le_neg_log_two`: the free energy is at most `-log 2`.
* `SpinGlasses.edwardsAndersonFreeEnergy_congr`: isomorphic graphs have the same free energy.

## References

* [P. Contucci, S. Graffi, *Monotonicity and thermodynamic limit for short range disordered models*,
  J. Stat. Phys. 115, 2004], Theorem 2, for Gaussian couplings.
-/

public section

open MeasureTheory ProbabilityTheory Real
open SimpleGraph (edgeCharacter)

namespace SpinGlasses

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {μ : Measure ℝ}

/-- The total free energy is minus the mean of the logarithm of the partition function. This holds
also for the empty graph. -/
theorem card_mul_edwardsAndersonFreeEnergy (G : SimpleGraph V) [Fintype G.edgeSet] (μ : Measure ℝ)
    (t : ℝ) :
    Fintype.card V * edwardsAndersonFreeEnergy G μ t = -∫ g : G.edgeSet → ℝ, log (∑ x : V → ℤˣ,
      exp (∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ))))
        ∂Measure.pi fun _ => μ := by
  rw [edwardsAndersonFreeEnergy_def]
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty G.edgeSet := ⟨fun e => by
      obtain ⟨e, he⟩ := e
      induction e with
      | _ a b => exact hV.elim a⟩
    simp
  · rw [mul_neg, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

omit [Fintype V] [DecidableEq V] in
/-- The character of the image of an edge under a map of the vertices. -/
theorem edgeCharacter_map {W : Type*} (f : W → V) (e : Sym2 W) (x : V → ℤˣ) :
    edgeCharacter (e.map f) x = edgeCharacter e (x ∘ f) := by
  induction e with
  | _ a b => simp [edgeCharacter]

section Disjoint

variable {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
  {H : ∀ i, SimpleGraph (W i)} [∀ i, Fintype (H i).edgeSet]

/-- The sum over all configurations of a product of functions of the spins in disjoint sets. -/
private theorem sum_prod_comp_eq {f : ∀ i, W i → V}
    (hf : Function.Injective fun p : Σ i, W i => f p.1 p.2) (Z : ∀ i, (W i → ℤˣ) → ℝ) :
    ∑ x : V → ℤˣ, ∏ i, Z i (x ∘ f i) =
      2 ^ (Fintype.card V : ℝ) / 2 ^ (∑ i, Fintype.card (W i) : ℝ) * ∏ i, ∑ y, Z i y := by
  classical
  have h := Fintype.sum_pi_prod_mul_comp_injective (fun (_ : V) (_ : ℤˣ) => (2 : ℝ)⁻¹)
    (fun _ => by simp) hf fun y : (Σ i, W i) → ℤˣ => ∏ i, Z i fun w => y ⟨i, w⟩
  have h2 : ∑ y : (Σ i, W i) → ℤˣ, ∏ i, Z i (fun w => y ⟨i, w⟩) = ∏ i, ∑ y, Z i y := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Fintype.sum_equiv (Equiv.piCurry fun (i : ι) (_ : W i) => ℤˣ) _ _ fun _ => rfl
  simp only [Finset.prod_const, Finset.card_univ, ← Finset.mul_sum, h2, Fintype.card_sigma] at h
  rw [← Nat.cast_sum, rpow_natCast, rpow_natCast]
  calc _ = 2 ^ Fintype.card V * ((2 : ℝ)⁻¹ ^ Fintype.card V *
        ∑ x : V → ℤˣ, ∏ i, Z i (x ∘ f i)) := by
        rw [← mul_assoc, ← mul_pow]
        norm_num
    _ = _ := by
        refine (congrArg _ h).trans ?_
        rw [inv_pow]
        ring

omit [Fintype V] [DecidableEq V] [Fintype ι] [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
  [∀ i, Fintype (H i).edgeSet] [Fintype G.edgeSet] in
/-- Maps of graphs with disjoint images have disjoint images of the edges. -/
private theorem injective_sigma_mapEdgeSet {φ : ∀ i, H i →g G}
    (hφ : Function.Injective fun p : Σ i, W i => φ p.1 p.2) :
    Function.Injective fun p : Σ i, (H i).edgeSet => (φ p.1).mapEdgeSet p.2 := by
  rintro ⟨i, e, he⟩ ⟨j, e', he'⟩ h
  have h' : (e.map fun w => (⟨i, w⟩ : Σ i, W i)) = e'.map fun w => (⟨j, w⟩ : Σ i, W i) := by
    refine Sym2.map.injective hφ ?_
    simpa [Sym2.map_map, Function.comp_def] using congrArg Subtype.val h
  induction e with
  | _ a b =>
    induction e' with
    | _ c d =>
      simp only [Sym2.map_mk, Sym2.eq_iff, Sigma.mk.injEq] at h'
      obtain ⟨⟨rfl, h1⟩, -, h2⟩ | ⟨⟨rfl, h1⟩, -, h2⟩ := h'
      · simp [eq_of_heq h1, eq_of_heq h2]
      · simp [eq_of_heq h1, eq_of_heq h2, Sym2.eq_swap]

omit [Fintype G.edgeSet] in
/-- If only the edges in the images of the graphs `H i` interact, then the partition function is a
product. -/
private theorem log_sum_exp_sigma_eq {φ : ∀ i, H i →g G}
    (hφ : Function.Injective fun p : Σ i, W i => φ p.1 p.2) (t : ℝ)
    (g : (Σ i, (H i).edgeSet) → ℝ) :
    log (∑ x : V → ℤˣ, exp (∑ p : Σ i, (H i).edgeSet,
      g p * (t * ((edgeCharacter ((φ p.1).mapEdgeSet p.2).val x : ℤ) : ℝ)))) =
      (Fintype.card V - ∑ i, (Fintype.card (W i) : ℝ)) * log 2 +
        ∑ i, log (∑ y : W i → ℤˣ, exp (∑ e : (H i).edgeSet,
          g ⟨i, e⟩ * (t * ((edgeCharacter e.val y : ℤ) : ℝ)))) := by
  let Z (i : ι) (y : W i → ℤˣ) : ℝ :=
    exp (∑ e : (H i).edgeSet, g ⟨i, e⟩ * (t * ((edgeCharacter e.val y : ℤ) : ℝ)))
  have h1 (x : V → ℤˣ) : exp (∑ p : Σ i, (H i).edgeSet,
      g p * (t * ((edgeCharacter ((φ p.1).mapEdgeSet p.2).val x : ℤ) : ℝ))) =
      ∏ i, Z i (x ∘ φ i) := by
    rw [Fintype.sum_sigma, exp_sum]
    refine Finset.prod_congr rfl fun i _ => congrArg exp (Finset.sum_congr rfl fun e _ => ?_)
    exact congrArg (fun u : ℤˣ => g ⟨i, e⟩ * (t * ((u : ℤ) : ℝ))) (edgeCharacter_map _ _ _)
  have hZ (i : ι) : (∑ y, Z i y) ≠ 0 :=
    (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty).ne'
  simp only [h1]
  rw [sum_prod_comp_eq hφ, ← rpow_sub two_pos, log_mul (by positivity)
    (Finset.prod_ne_zero_iff.2 fun i _ => hZ i)]
  exact congrArg₂ _ (log_rpow two_pos _) (log_prod fun i _ => hZ i)

/-- **Superadditivity of the pressure** for independent couplings with the mean zero. Let `φ i` map
the graphs `H i` into `G` with disjoint images. Then the total free energy of `G` is at most the
sum of the total free energies of the `H i`, minus `log 2` for each vertex outside the images. -/
theorem card_mul_edwardsAndersonFreeEnergy_le_sum [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x) μ) (h0 : ∫ x, x ∂μ = 0) (φ : ∀ i, H i →g G)
    (hφ : Function.Injective fun p : Σ i, W i => φ p.1 p.2) (t : ℝ) :
    Fintype.card V * edwardsAndersonFreeEnergy G μ t ≤
      ∑ i, Fintype.card (W i) * edwardsAndersonFreeEnergy (H i) μ t -
        (Fintype.card V - ∑ i, (Fintype.card (W i) : ℝ)) * log 2 := by
  have key := integral_log_integral_exp_sum_inner_comp_embedding_le
    (η := (Measure.count : Measure (V → ℤˣ)))
    (a := fun (e : G.edgeSet) x => t * ((edgeCharacter e.val x : ℤ) : ℝ)) (A := fun _ => |t|)
    (fun e => (measurable_of_finite _).aestronglyMeasurable)
    (fun e => ae_of_all _ fun x => by simp [abs_unit_intCast]) (μ := fun _ => μ)
    (fun _ => hμ) (fun _ => h0) ⟨_, injective_sigma_mapEdgeSet hφ⟩
  have hmp (i : ι) := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Σ i, (H i).edgeSet => μ) (.sigmaMk i)
  have hi (i : ι) := integrable_log_sum_exp_edgeCharacter (G := H i) hμ t
  have hi' (i : ι) : Integrable (fun g : (Σ i, (H i).edgeSet) → ℝ =>
      log (∑ y : W i → ℤˣ, exp (∑ e : (H i).edgeSet,
        g ⟨i, e⟩ * (t * ((edgeCharacter e.val y : ℤ) : ℝ))))) (Measure.pi fun _ => μ) :=
    (hmp i).integrable_comp_of_integrable (hi i)
  have hint (i : ι) : ∫ g : (Σ i, (H i).edgeSet) → ℝ, log (∑ y : W i → ℤˣ,
      exp (∑ e : (H i).edgeSet, g ⟨i, e⟩ * (t * ((edgeCharacter e.val y : ℤ) : ℝ))))
        ∂Measure.pi (fun _ => μ) = -(Fintype.card (W i) * edwardsAndersonFreeEnergy (H i) μ t) := by
    rw [card_mul_edwardsAndersonFreeEnergy, neg_neg]
    conv_rhs => rw [← (hmp i).map_eq]
    exact (integral_map (hmp i).aemeasurable
      (by rw [(hmp i).map_eq]; exact (hi i).aestronglyMeasurable)).symm
  simp only [integral_count, RCLike.inner_apply, conj_trivial, mul_comm (t * _),
    Function.Embedding.coeFn_mk, log_sum_exp_sigma_eq hφ] at key
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hi' i),
    integral_finsetSum _ fun i _ => hi' i] at key
  simp only [hint, Finset.sum_neg_distrib, integral_const, probReal_univ, one_smul] at key
  rw [card_mul_edwardsAndersonFreeEnergy]
  linarith

end Disjoint

/-- **The free energy decreases in the set of edges**, for independent couplings with the mean
zero. -/
theorem edwardsAndersonFreeEnergy_anti [IsProbabilityMeasure μ] (hμ : Integrable (fun x => x) μ)
    (h0 : ∫ x, x ∂μ = 0) {G' : SimpleGraph V} [Fintype G'.edgeSet] (hG : G' ≤ G) (t : ℝ) :
    edwardsAndersonFreeEnergy G μ t ≤ edwardsAndersonFreeEnergy G' μ t := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [edwardsAndersonFreeEnergy_def]
  have h := card_mul_edwardsAndersonFreeEnergy_le_sum hμ h0
    (fun _ : Unit => SimpleGraph.Hom.ofLE hG) (fun p q h => Sigma.ext rfl (heq_of_eq h)) t
  simp only [Finset.univ_unique, Finset.sum_singleton, sub_self, zero_mul, sub_zero] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.2 Fintype.card_pos)

/-- **Removing edges, for fixed couplings:** the logarithm of the partition function of `G` is at
most that of the subgraph with the edges `i e` plus the sum of `|g e t|` over the other edges. -/
private theorem log_sum_exp_le_add_sum_compl {G' : SimpleGraph V} [Fintype G'.edgeSet]
    (i : G'.edgeSet ↪ G.edgeSet) (hi : ∀ e, (i e).val = e.val) (g : G.edgeSet → ℝ) (t : ℝ) :
    log (∑ x : V → ℤˣ, exp (∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ)))) ≤
      log (∑ x : V → ℤˣ, exp (∑ e : G'.edgeSet,
        g (i e) * (t * ((edgeCharacter e.val x : ℤ) : ℝ)))) +
          ∑ e ∈ (Finset.univ.map i)ᶜ, |g e| * |t| := by
  have h := abs_log_sum_exp_sub_le_of_forall
    (fun x : V → ℤˣ => ∑ e : G'.edgeSet, g (i e) * (t * ((edgeCharacter e.val x : ℤ) : ℝ)))
    (fun x => ∑ e ∈ (Finset.univ.map i)ᶜ, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ))) 0
    (M := ∑ e ∈ (Finset.univ.map i)ᶜ, |g e| * |t|) fun x => by
      rw [Pi.zero_apply, sub_zero]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun e _ => ?_)
      rw [abs_mul, abs_mul, abs_unit_intCast, mul_one]
  have h2 (x : V → ℤˣ) : ∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ)) =
      ∑ e ∈ (Finset.univ.map i)ᶜ, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ)) +
        ∑ e : G'.edgeSet, g (i e) * (t * ((edgeCharacter e.val x : ℤ) : ℝ)) := by
    rw [← Finset.sum_compl_add_sum (Finset.univ.map i), Finset.sum_map]
    simp only [hi]
  simp only [h2]
  simp only [Pi.zero_apply, zero_add] at h
  linarith [(abs_le.1 h).2]

/-- **The free energy depends only weakly on a few edges.** If edges are removed from `G`, the free
energy decreases by at most the number of the removed edges divided by the number of vertices, times
`|t| 𝔼 |g|`. The mean of the couplings does not need to be zero. -/
theorem edwardsAndersonFreeEnergy_le_add_of_le [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x) μ) {G' : SimpleGraph V} [Fintype G'.edgeSet] (hG : G' ≤ G)
    (t : ℝ) :
    edwardsAndersonFreeEnergy G' μ t ≤ edwardsAndersonFreeEnergy G μ t +
      (G.edgeFinset.card - G'.edgeFinset.card : ℝ) / Fintype.card V * (|t| * ∫ x, |x| ∂μ) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [edwardsAndersonFreeEnergy_def]
  have hN : (0 : ℝ) < Fintype.card V := by positivity
  let i : G'.edgeSet ↪ G.edgeSet := ⟨Set.inclusion (SimpleGraph.edgeSet_mono hG),
    Set.inclusion_injective _⟩
  have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : G.edgeSet => μ) i
  have hi := integrable_log_sum_exp_edgeCharacter (G := G) hμ t
  have hi' := integrable_log_sum_exp_edgeCharacter (G := G') hμ t
  have hi2 : Integrable (fun g : G.edgeSet → ℝ => log (∑ x : V → ℤˣ, exp (∑ e : G'.edgeSet,
      g (i e) * (t * ((edgeCharacter e.val x : ℤ) : ℝ))))) (Measure.pi fun _ => μ) :=
    hmp.integrable_comp_of_integrable hi'
  have hd (e : G.edgeSet) : Integrable (fun g : G.edgeSet → ℝ => |g e| * |t|)
      (Measure.pi fun _ => μ) :=
    ((measurePreserving_eval (fun _ : G.edgeSet => μ) e).integrable_comp_of_integrable
      hμ.abs).mul_const _
  have h3 := integrable_finsetSum (Finset.univ.map i)ᶜ fun e _ => hd e
  have hpt (g : G.edgeSet → ℝ) := log_sum_exp_le_add_sum_compl i (fun _ => rfl) g t
  have hint := integral_mono hi (hi2.fun_add h3) hpt
  have hcomp : ∫ g : G.edgeSet → ℝ, log (∑ x : V → ℤˣ, exp (∑ e : G'.edgeSet,
      g (i e) * (t * ((edgeCharacter e.val x : ℤ) : ℝ)))) ∂(Measure.pi fun _ => μ) =
      ∫ g, log (∑ x : V → ℤˣ, exp (∑ e : G'.edgeSet,
        g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ)))) ∂(Measure.pi fun _ => μ) :=
    hmp.hasLaw.integral_comp hi'.aestronglyMeasurable
  have hsum : ∫ g : G.edgeSet → ℝ, ∑ e ∈ (Finset.univ.map i)ᶜ, |g e| * |t|
      ∂(Measure.pi fun _ => μ) =
      (G.edgeFinset.card - G'.edgeFinset.card : ℝ) * (|t| * ∫ x, |x| ∂μ) := by
    rw [integral_finsetSum _ fun e _ => hd e]
    have h4 (e : G.edgeSet) : ∫ g : G.edgeSet → ℝ, |g e| * |t| ∂(Measure.pi fun _ => μ) =
        |t| * ∫ x, |x| ∂μ := by
      rw [integral_mul_const, integral_comp_eval (μ := fun _ : G.edgeSet => μ) (i := e)
        (f := fun x : ℝ => |x|) hμ.abs.aestronglyMeasurable, mul_comm]
    simp only [h4, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _), Finset.card_map]
    simp only [Finset.card_univ, ← SimpleGraph.edgeFinset_card]
  rw [integral_add hi2 h3, hcomp, hsum] at hint
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hN]
  linarith [card_mul_edwardsAndersonFreeEnergy G μ t, card_mul_edwardsAndersonFreeEnergy G' μ t]

/-- **The free energy is at most `-log 2`**, for independent couplings with the mean zero. The
number `-log 2` is the free energy without interaction. -/
theorem edwardsAndersonFreeEnergy_le_neg_log_two [Nonempty V] [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x) μ) (h0 : ∫ x, x ∂μ = 0) (t : ℝ) :
    edwardsAndersonFreeEnergy G μ t ≤ -log 2 := by
  have h := card_mul_edwardsAndersonFreeEnergy_le_sum (G := G) (H := fun _ : Empty => G) hμ h0
    (fun i => i.elim) (fun p => p.1.elim) t
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, zero_sub] at h
  exact le_of_mul_le_mul_left (h.trans_eq (mul_neg _ _).symm) (Nat.cast_pos.2 Fintype.card_pos)

/-- **Isomorphic graphs have the same free energy**, for every law of the couplings. -/
theorem edwardsAndersonFreeEnergy_congr {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [Fintype H.edgeSet] (φ : H ≃g G) (μ : Measure ℝ) (t : ℝ) :
    edwardsAndersonFreeEnergy G μ t = edwardsAndersonFreeEnergy H μ t := by
  have hmp := TauCeti.measurePreserving_pi_comp_equiv (fun _ => μ) φ.mapEdgeSet
  simp only [edwardsAndersonFreeEnergy_def]
  rw [Fintype.card_congr φ.toEquiv, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  refine congrArg (fun u => -(_ * u)) (integral_congr_ae (.of_forall fun g => congrArg log ?_))
  refine Fintype.sum_equiv (φ.toEquiv.arrowCongr (.refl _)).symm _ _ fun x => congrArg exp ?_
  refine Fintype.sum_equiv φ.mapEdgeSet.symm _ _ fun e => ?_
  obtain ⟨e, rfl⟩ := φ.mapEdgeSet.surjective e
  rw [Equiv.symm_apply_apply]
  exact congrArg (fun u : ℤˣ => _ * (t * ((u : ℤ) : ℝ))) (edgeCharacter_map _ _ _)

end SpinGlasses
