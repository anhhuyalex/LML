/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogPartitionCoshBound
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogPartitionUniversality
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.LogCoshFourthMoment
import Mathlib.MeasureTheory.Integral.Pi
import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.DegreeBound
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# The free energy of the Edwards–Anderson model on a finite graph

The Edwards–Anderson model on a finite graph `G = (V, E)` has the configurations `x : V → ℤˣ` and
the random energy `t ∑_{e ∈ E} g e x_e`, where `x_e` is the product of the two spins of the edge `e`
and the couplings `g e` are independent with one law `μ`. Its free energy is
`F_G(t) = -|V|⁻¹ 𝔼 log ∑_x exp (t ∑ₑ g e x_e)`.

If every vertex has the degree `z`, then the natural strength of the couplings is `t = β / √z`. The
Sherrington–Kirkpatrick model with `N` spins is the model on the complete graph with `t = β / √N`.

This file proves the bounds that hold for every finite graph. No symmetry of the graph is used.

## Main definitions

* `SpinGlasses.edwardsAndersonFreeEnergy`: the free energy `F_G(t)` for couplings with the law `μ`.

## Main results

* `SpinGlasses.neg_log_two_sub_le_edwardsAndersonFreeEnergy`: the lower bound
  `-log 2 - |E| / |V| 𝔼 log cosh (t g) ≤ F_G(t)` for symmetric couplings.
* `SpinGlasses.neg_log_two_sub_sq_add_le_edwardsAndersonFreeEnergy`: for Gaussian couplings and
  degrees at most `z`, `-log 2 - β² / 4 + β⁴ / (8 z) - β⁶ / (6 z²) ≤ F_G(β / √z)`.
* `SpinGlasses.abs_edwardsAndersonFreeEnergy_sub_gaussian_le`: the free energy depends only weakly
  on the law of the couplings.
* `SpinGlasses.edwardsAndersonFreeEnergy_neg`: for symmetric couplings the free energy is even in
  `t`.

## References

* [E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards-Anderson model in large dimension*,
  arXiv:2612.39737, 2026], Section 6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open SimpleGraph (edgeCharacter)

namespace SpinGlasses

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- **The free energy of the Edwards–Anderson model** on a finite graph `G`,
`-|V|⁻¹ 𝔼 log ∑_x exp (t ∑ₑ g e x_e)`. The couplings `g e` of the edges are independent with the law
`μ`, the number `t` is their strength, and `x_e` is the product of the spins at the two ends of
`e`. -/
noncomputable def edwardsAndersonFreeEnergy (G : SimpleGraph V) [Fintype G.edgeSet] (μ : Measure ℝ)
    (t : ℝ) : ℝ :=
  -((Fintype.card V : ℝ)⁻¹ * ∫ g : G.edgeSet → ℝ, log (∑ x : V → ℤˣ,
    exp (∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ)))) ∂Measure.pi fun _ => μ)

theorem edwardsAndersonFreeEnergy_def (G : SimpleGraph V) [Fintype G.edgeSet] (μ : Measure ℝ)
    (t : ℝ) :
    edwardsAndersonFreeEnergy G μ t = -((Fintype.card V : ℝ)⁻¹ * ∫ g : G.edgeSet → ℝ,
      log (∑ x : V → ℤˣ, exp (∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ))))
        ∂Measure.pi fun _ => μ) := rfl

omit [DecidableEq V] in
/-- The energy of the Edwards–Anderson model is the energy of the Ising model with the couplings
`t J e` and without a field. -/
theorem sum_mul_edgeCharacter_eq_isingEnergy (J : Sym2 V → ℝ) (t : ℝ) (x : V → ℤˣ) :
    ∑ e : G.edgeSet, J e.val * (t * ((edgeCharacter e.val x : ℤ) : ℝ)) =
      G.isingEnergy 0 (fun e => t * J e) x := by
  have h := Finset.sum_subtype (F := inferInstanceAs (Fintype G.edgeSet)) G.edgeFinset
    (fun _ => SimpleGraph.mem_edgeFinset) fun e => t * J e * (e.map fun v => (x v : ℝ)).mul
  simp only [SimpleGraph.isingEnergy_apply, h, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add, SimpleGraph.intCast_edgeCharacter]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The free energy as a mean over independent random variables `X e` with the law `μ`, on any
probability space. -/
theorem edwardsAndersonFreeEnergy_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : G.edgeSet → Ω → ℝ} (hX : iIndepFun X P) {μ : Measure ℝ} (hμ : ∀ e, HasLaw (X e) μ P)
    (t : ℝ) :
    edwardsAndersonFreeEnergy G μ t = -((Fintype.card V : ℝ)⁻¹ * ∫ ω, log (∑ x : V → ℤˣ,
      exp (∑ e : G.edgeSet, X e ω * (t * ((edgeCharacter e.val x : ℤ) : ℝ)))) ∂P) := by
  have := hX.isProbabilityMeasure
  have h := (iIndepFun_iff_map_fun_eq_pi_map fun e => (hμ e).aemeasurable).1 hX
  simp only [fun e => (hμ e).map_eq] at h
  rw [edwardsAndersonFreeEnergy_def, ← h, integral_map (.of_eval fun e => (hμ e).aemeasurable)
    (Measurable.aestronglyMeasurable (by fun_prop))]

/-- The free energy at `-t` is the free energy at `t`, if the law of the couplings is symmetric. -/
theorem edwardsAndersonFreeEnergy_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsNegInvariant]
    (t : ℝ) : edwardsAndersonFreeEnergy G μ (-t) = edwardsAndersonFreeEnergy G μ t := by
  have h := edwardsAndersonFreeEnergy_eq_integral (G := G) (P := Measure.pi fun _ => μ)
    (X := fun e g => -g e) (μ := μ)
    (iIndepFun_pi (X := fun _ x => -x) fun _ => measurable_neg.aemeasurable)
    (fun e => (HasLaw.mk measurable_neg.aemeasurable (Measure.map_neg_eq_self μ)).comp
      (measurePreserving_eval (fun _ => μ) e).hasLaw) t
  rw [h, edwardsAndersonFreeEnergy_def]
  simp only [neg_mul, mul_neg]

/-- The logarithm of the partition function is integrable if the couplings are integrable. -/
theorem integrable_log_sum_exp_edgeCharacter {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x) μ) (t : ℝ) :
    Integrable (fun g : G.edgeSet → ℝ => log (∑ x : V → ℤˣ,
      exp (∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ)))))
        (Measure.pi fun _ => μ) := by
  have h := integrable_log_integral_exp_sum_inner (η := (Measure.count : Measure (V → ℤˣ)))
    (a := fun (e : G.edgeSet) x => t * ((edgeCharacter e.val x : ℤ) : ℝ)) (A := fun _ => |t|)
    (fun e => (measurable_of_finite _).aestronglyMeasurable)
    (fun e => ae_of_all _ fun x => by simp [abs_unit_intCast]) (μ := fun _ => μ) fun _ => hμ.norm
  simpa only [integral_count, RCLike.inner_apply, conj_trivial, mul_comm (t * _)] using h

/-- **A lower bound for every law of the couplings with a finite mean:** the free energy is at least
`-log 2 - |E| / |V| |t| 𝔼 |g|`. For symmetric laws
`neg_log_two_sub_le_edwardsAndersonFreeEnergy` is better. -/
theorem neg_log_two_sub_abs_le_edwardsAndersonFreeEnergy {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x) μ) (t : ℝ) :
    -log 2 - G.edgeFinset.card / Fintype.card V * (|t| * ∫ x, |x| ∂μ) ≤
      edwardsAndersonFreeEnergy G μ t := by
  have hp (g : G.edgeSet → ℝ) : log (∑ x : V → ℤˣ,
      exp (∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ)))) ≤
      Fintype.card V * log 2 + ∑ e, |g e| * |t| := by
    have h := abs_log_integral_exp_sum_inner_sub_le (η := (Measure.count : Measure (V → ℤˣ)))
      (a := fun (e : G.edgeSet) x => t * ((edgeCharacter e.val x : ℤ) : ℝ)) (A := fun _ => |t|)
      (fun e => (measurable_of_finite _).aestronglyMeasurable)
      (fun e => ae_of_all _ fun x => by simp [abs_unit_intCast]) g 0
    simp only [integral_count, RCLike.inner_apply, conj_trivial, mul_comm (t * _), Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, exp_zero, sub_zero, Real.norm_eq_abs] at h
    have h2 : log (∑ _x : V → ℤˣ, (1 : ℝ)) = Fintype.card V * log 2 := by simp [log_pow]
    linarith [le_of_abs_le h]
  have hi (e : G.edgeSet) : Integrable (fun g : G.edgeSet → ℝ => |g e| * |t|)
      (Measure.pi fun _ => μ) :=
    (integrable_comp_eval (μ := fun _ : G.edgeSet => μ) (i := e) hμ.abs).mul_const _
  have h := integral_mono (integrable_log_sum_exp_edgeCharacter (G := G) hμ t)
    ((integrable_const (Fintype.card V * log 2)).add (integrable_finsetSum _ fun e _ => hi e)) hp
  have he (e : G.edgeSet) : ∫ g : G.edgeSet → ℝ, |g e| ∂Measure.pi (fun _ => μ) = ∫ x, |x| ∂μ :=
    integral_comp_eval (μ := fun _ : G.edgeSet => μ) (i := e) (f := fun x : ℝ => |x|)
      hμ.abs.aestronglyMeasurable
  rw [integral_add' (integrable_const _) (integrable_finsetSum _ fun e _ => hi e),
    integral_finsetSum _ fun e _ => hi e] at h
  simp only [integral_mul_const, he, integral_const, probReal_univ, one_smul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← G.edgeFinset_card] at h
  rw [edwardsAndersonFreeEnergy_def]
  rcases (Fintype.card V).eq_zero_or_pos with hV | hV
  · simp [hV, log_nonneg one_le_two]
  · have h1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 (Fintype.card V).cast_nonneg)
    have h2 : (Fintype.card V : ℝ)⁻¹ * (Fintype.card V * log 2 +
        G.edgeFinset.card * ((∫ x, |x| ∂μ) * |t|)) =
        log 2 + G.edgeFinset.card / Fintype.card V * (|t| * ∫ x, |x| ∂μ) := by
      field_simp
    linarith

section LowerBound

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **The lower bound of the free energy** of the Edwards–Anderson model on a finite graph. If the
couplings have a symmetric law with a finite mean, then
`-log 2 - |E| / |V| 𝔼 log cosh (t g) ≤ F_G(t)`. -/
theorem neg_log_two_sub_le_edwardsAndersonFreeEnergy [μ.IsNegInvariant]
    (hμ : Integrable (fun x => x) μ) (t : ℝ) :
    -log 2 - G.edgeFinset.card / Fintype.card V * ∫ x, log (cosh (t * x)) ∂μ ≤
      edwardsAndersonFreeEnergy G μ t := by
  have h := integral_log_integral_exp_sum_mul_le_of_isNegInvariant
    (η := (Measure.count : Measure (V → ℤˣ)))
    (a := fun (e : G.edgeSet) x => t * ((edgeCharacter e.val x : ℤ) : ℝ)) (A := fun _ => |t|)
    (fun e => (measurable_of_finite _).aemeasurable)
    (fun e => ae_of_all _ fun x => by rw [abs_mul, abs_unit_intCast, mul_one]) (μ := fun _ => μ)
    fun _ => hμ
  have hc (x : ℝ) : cosh (|t| * x) = cosh (t * x) := by
    rcases abs_choice t with ht | ht <;> simp [ht]
  simp only [integral_count, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← G.edgeFinset_card] at h
  have hu : log ((Measure.count : Measure (V → ℤˣ)).real Set.univ) = Fintype.card V * log 2 := by
    simp [measureReal_def, Measure.count_apply_finite, log_pow]
  rw [hu] at h
  rw [edwardsAndersonFreeEnergy_def]
  rcases (Fintype.card V).eq_zero_or_pos with hV | hV
  · simp [hV, log_nonneg one_le_two]
  · have h1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 (Fintype.card V).cast_nonneg)
    have h2 : (Fintype.card V : ℝ)⁻¹ * (Fintype.card V * log 2 +
        G.edgeFinset.card * ∫ x, log (cosh (t * x)) ∂μ) =
        log 2 + G.edgeFinset.card / Fintype.card V * ∫ x, log (cosh (t * x)) ∂μ := by
      field_simp
    linarith

omit [DecidableEq V] [Fintype G.edgeSet] in
/-- If every vertex has at most the degree `z`, then there are at most `z / 2` edges per vertex. -/
private theorem card_edgeFinset_div_card_le [Fintype G.edgeSet] [DecidableRel G.Adj] {z : ℕ}
    (hG : ∀ v, G.degree v ≤ z) : (G.edgeFinset.card : ℝ) / Fintype.card V ≤ z / 2 := by
  have h : 2 * (G.edgeFinset.card : ℝ) ≤ Fintype.card V * z := by
    exact_mod_cast SimpleGraph.two_mul_card_edgeFinset_le_card_mul hG
  rcases (Fintype.card V).eq_zero_or_pos with hV | hV
  · simp only [hV, Nat.cast_zero, div_zero]
    positivity
  · rw [div_le_iff₀ (by positivity)]
    linarith

/-- The bound `-log 2 - z / 2 |t| 𝔼 |g|` for a graph with degrees at most `z` and any law of the
couplings with a finite mean. -/
theorem neg_log_two_sub_abs_le_edwardsAndersonFreeEnergy_of_degree_le [DecidableRel G.Adj]
    (hμ : Integrable (fun x => x) μ) {z : ℕ} (hG : ∀ v, G.degree v ≤ z) (t : ℝ) :
    -log 2 - z / 2 * (|t| * ∫ x, |x| ∂μ) ≤ edwardsAndersonFreeEnergy G μ t := by
  refine le_trans ?_ (neg_log_two_sub_abs_le_edwardsAndersonFreeEnergy hμ t)
  have := mul_le_mul_of_nonneg_right (card_edgeFinset_div_card_le hG) (mul_nonneg (abs_nonneg t)
    (integral_nonneg fun x => abs_nonneg x : 0 ≤ ∫ x, |x| ∂μ))
  linarith

/-- **The lower bound of the free energy for bounded degrees** (Marinari, Mourrat and Parisi,
Proposition 6.2, there for Gaussian couplings and regular graphs). If every vertex has at most the
degree `z` and the couplings have a symmetric law with a finite mean, then
`-log 2 - z / 2 𝔼 log cosh (β g / √z) ≤ F_G(β / √z)`. -/
theorem neg_log_two_sub_le_edwardsAndersonFreeEnergy_of_degree_le [DecidableRel G.Adj]
    [μ.IsNegInvariant] (hμ : Integrable (fun x => x) μ) {z : ℕ} (hG : ∀ v, G.degree v ≤ z)
    (β : ℝ) :
    -log 2 - z / 2 * ∫ x, log (cosh (β / √z * x)) ∂μ ≤
      edwardsAndersonFreeEnergy G μ (β / √z) := by
  refine le_trans ?_ (neg_log_two_sub_le_edwardsAndersonFreeEnergy hμ _)
  have := mul_le_mul_of_nonneg_right (card_edgeFinset_div_card_le hG)
    (integral_nonneg fun x => log_cosh_nonneg (β / √z * x) :
      0 ≤ ∫ x, log (cosh (β / √z * x)) ∂μ)
  linarith

end LowerBound

/-- **The expansion of the lower bound for Gaussian couplings** (Marinari, Mourrat and Parisi,
Proposition 6.2 and (1.9), there without an explicit constant). If all degrees are at most `z`,
`-log 2 - β² / 4 + β⁴ / (8 z) - β⁶ / (6 z²) ≤ F_G(β / √z)`. -/
theorem neg_log_two_sub_sq_add_le_edwardsAndersonFreeEnergy [DecidableRel G.Adj] {z : ℕ}
    (hG : ∀ v, G.degree v ≤ z) (β : ℝ) :
    -log 2 - β ^ 2 / 4 + β ^ 4 / (8 * z) - β ^ 6 / (6 * z ^ 2) ≤
      edwardsAndersonFreeEnergy G (gaussianReal 0 1) (β / √z) := by
  refine le_trans ?_ (neg_log_two_sub_le_edwardsAndersonFreeEnergy_of_degree_le
    ((memLp_id_gaussianReal 1).integrable le_rfl) hG β)
  have h := mul_le_mul_of_nonneg_left (integral_log_cosh_mul_gaussianReal_le (β / √z))
    (by positivity : (0 : ℝ) ≤ z / 2)
  suffices (z : ℝ) / 2 * ((β / √z) ^ 2 / 2 - (β / √z) ^ 4 / 4 + (β / √z) ^ 6 / 3) ≤
      β ^ 2 / 4 - β ^ 4 / (8 * z) + β ^ 6 / (6 * z ^ 2) by linarith
  rcases z.eq_zero_or_pos with rfl | hz
  · simp only [Nat.cast_zero, zero_div, zero_mul, mul_zero, div_zero, sub_zero, add_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · have hs : √(z : ℝ) ^ 2 = z := sq_sqrt z.cast_nonneg
    rw [show (β / √(z : ℝ)) ^ 4 = β ^ 4 / (√z ^ 2) ^ 2 by ring,
      show (β / √(z : ℝ)) ^ 6 = β ^ 6 / (√z ^ 2) ^ 3 by ring, div_pow, hs]
    refine le_of_eq ?_
    field_simp
    ring

section Universality

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **The free energy depends only weakly on the law of the couplings.** Let the couplings have the
mean `0`, the variance `1` and a finite third absolute moment. If they are replaced by standard
Gaussian couplings, then the free energy changes by at most
`|E| / |V| |t|³ / 6 (𝔼 |J|³ + 2)`. -/
theorem abs_edwardsAndersonFreeEnergy_sub_gaussian_le (h1 : ∫ x, x ∂μ = 0)
    (h2 : ∫ x, x ^ 2 ∂μ = 1) (h3 : Integrable (fun x => |x| ^ 3) μ) (t : ℝ) :
    |edwardsAndersonFreeEnergy G μ t - edwardsAndersonFreeEnergy G (gaussianReal 0 1) t| ≤
      G.edgeFinset.card / Fintype.card V * (|t| ^ 3 / 6 * ((∫ x, |x| ^ 3 ∂μ) + 2)) := by
  have h := abs_integral_log_integral_exp_sum_mul_sub_gaussian_le
    (η := (Measure.count : Measure (V → ℤˣ))) (P := Measure.pi fun _ : G.edgeSet => μ)
    (X := fun e g => g e)
    (a := fun (e : G.edgeSet) x => t * ((edgeCharacter e.val x : ℤ) : ℝ)) (A := fun _ => |t|)
    (fun e => (measurable_of_finite _).aemeasurable)
    (fun e => ae_of_all _ fun x => by rw [abs_mul, abs_unit_intCast, mul_one])
    (iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id)
    (fun e => (measurable_pi_apply e).aemeasurable)
    (fun e => integrable_comp_eval (μ := fun _ : G.edgeSet => μ) (i := e) h3)
    (fun e => (integral_comp_eval (μ := fun _ : G.edgeSet => μ) (i := e)
      aestronglyMeasurable_id).trans h1)
    (fun e => (integral_comp_eval (μ := fun _ : G.edgeSet => μ) (i := e)
      (f := fun x : ℝ => x ^ 2) (Measurable.aestronglyMeasurable (by fun_prop))).trans h2)
  have h4 (e : G.edgeSet) : ∫ g : G.edgeSet → ℝ, |g e| ^ 3 ∂Measure.pi (fun _ => μ) =
      ∫ x, |x| ^ 3 ∂μ := integral_comp_eval (μ := fun _ : G.edgeSet => μ) (i := e)
    (f := fun x : ℝ => |x| ^ 3) h3.aestronglyMeasurable
  simp only [integral_count, h4, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← G.edgeFinset_card] at h
  have hN : 0 ≤ (Fintype.card V : ℝ)⁻¹ := inv_nonneg.2 (Fintype.card V).cast_nonneg
  simp only [edwardsAndersonFreeEnergy_def, neg_sub_neg, ← mul_sub, abs_mul, abs_of_nonneg hN]
  rw [abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left h hN).trans_eq (by ring)

/-- **Couplings that are not Gaussian, for bounded degrees** (Marinari, Mourrat and Parisi,
Proposition 6.1, there for regular graphs). Let every vertex have at most the degree `z`, and let
the couplings have the mean `0`, the variance `1` and a finite third absolute moment. If they are
replaced by standard Gaussian couplings, then the free energy changes by at most
`|β|³ / (12 √z) (𝔼 |J|³ + 2)`. -/
theorem abs_edwardsAndersonFreeEnergy_sub_gaussian_le_of_degree_le [DecidableRel G.Adj]
    (h1 : ∫ x, x ∂μ = 0) (h2 : ∫ x, x ^ 2 ∂μ = 1) (h3 : Integrable (fun x => |x| ^ 3) μ) {z : ℕ}
    (hG : ∀ v, G.degree v ≤ z) (β : ℝ) :
    |edwardsAndersonFreeEnergy G μ (β / √z) -
        edwardsAndersonFreeEnergy G (gaussianReal 0 1) (β / √z)| ≤
      |β| ^ 3 / (12 * √z) * ((∫ x, |x| ^ 3 ∂μ) + 2) := by
  have h0 : 0 ≤ ∫ x, |x| ^ 3 ∂μ := integral_nonneg fun x => by positivity
  refine (abs_edwardsAndersonFreeEnergy_sub_gaussian_le h1 h2 h3 _).trans
    ((mul_le_mul_of_nonneg_right (card_edgeFinset_div_card_le hG) (by positivity)).trans_eq ?_)
  rcases z.eq_zero_or_pos with rfl | hz
  · simp
  · have hs : √(z : ℝ) ^ 2 = z := sq_sqrt z.cast_nonneg
    have hz0 : 0 < √(z : ℝ) := by positivity
    rw [abs_div, abs_of_pos hz0]
    nth_rw 1 [← hs]
    field_simp
    ring

end Universality

end SpinGlasses
