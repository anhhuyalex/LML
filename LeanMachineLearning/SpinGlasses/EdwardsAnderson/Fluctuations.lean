/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogPartitionLinear
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogPartitionVarianceLowerBound
import LeanMachineLearning.ForMathlib.Probability.SlutskyTightness
import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.DegreeBound
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Fluctuations of the free energy of the Edwards–Anderson model

Let `Z` be the partition function of the Edwards–Anderson model on a finite graph with independent
couplings of the strength `t`. If the couplings have finite second moments, then the variance of
`log Z` is at most a constant times the number of edges. For symmetric couplings and a graph with
degrees at most `z` it is also at least a constant times the number of edges. This constant depends
only on `z`, `t` and the law of the couplings. It is positive if `t ≠ 0` and the absolute value of a
coupling is not constant (`variance_log_one_add_pos`). The last condition cannot be removed: for
couplings `±J` on a tree, `log Z` does not depend on the couplings.

So the free energy of the model in a finite dimension has fluctuations of the largest possible
order. In the words of Chatterjee, it is not superconcentrated.

## Main results

* `SpinGlasses.memLp_and_variance_log_sum_exp_edgeCharacter_le`: the upper bound.
* `SpinGlasses.card_mul_variance_le_variance_log_sum_exp_edgeCharacter`: the lower bound.
* `SpinGlasses.variance_log_one_add_pos`: the constant in the lower bound is positive.

## References

* S. Chatterjee, *Disorder chaos and multiple valleys in spin glasses*, arXiv:0907.3381, Theorem
  1.8: the lower bound for Gaussian couplings, with other constants.
-/

public section

open MeasureTheory ProbabilityTheory Real SimpleGraph

namespace SpinGlasses

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **An upper bound for the fluctuations:** if the couplings have a finite second moment, then the
variance of `log Z` is at most `|E| t² Var g`. -/
theorem memLp_and_variance_log_sum_exp_edgeCharacter_le (hμ : MemLp (fun x => x) 2 μ) (t : ℝ) :
    MemLp (fun g : G.edgeSet → ℝ => log (∑ x : V → ℤˣ,
      exp (∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ))))) 2
        (Measure.pi fun _ => μ) ∧
    Var[fun g : G.edgeSet → ℝ => log (∑ x : V → ℤˣ,
      exp (∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ))));
        Measure.pi fun _ => μ] ≤ G.edgeFinset.card * (t ^ 2 * Var[fun x => x; μ]) := by
  have h := memLp_and_variance_log_integral_exp_sum_mul_le
    (η := (Measure.count : Measure (V → ℤˣ)))
    (a := fun (e : G.edgeSet) x => t * ((edgeCharacter e.val x : ℤ) : ℝ)) (A := fun _ => |t|)
    (fun e => (measurable_of_finite _).aestronglyMeasurable)
    (fun e => ae_of_all _ fun x => by rw [abs_mul, abs_unit_intCast, mul_one]) (μ := fun _ => μ)
    fun _ => hμ
  simpa only [integral_count, sq_abs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← G.edgeFinset_card] using h

omit [Fintype V] [Fintype G.edgeSet] in
/-- A change of the sign of the spin at `v` changes the sign of the terms of the edges at `v`. -/
private lemma edgeCharacter_mulSingle (v : V) (e : Sym2 V) (he : ¬ e.IsDiag) :
    edgeCharacter e (Pi.mulSingle v (-1)) = if v ∈ e then -1 else 1 := by
  induction e with
  | _ a b =>
    have hab : a ≠ b := by simpa using he
    rcases eq_or_ne v a with rfl | ha
    · simp [edgeCharacter, Pi.mulSingle_eq_of_ne hab.symm]
    · rcases eq_or_ne v b with rfl | hb
      · simp [edgeCharacter, Pi.mulSingle_eq_of_ne hab]
      · simp [edgeCharacter, ha, hb, ha.symm, hb.symm]

/-- The total strength of the couplings at one vertex is at most four times the bound for its mean
with probability at least `1 / 2`. -/
private lemma half_le_measureReal_sum_incident [DecidableRel G.Adj]
    (hμ : Integrable (fun x => x) μ) {z : ℕ} (hG : ∀ v, G.degree v ≤ z) {t : ℝ}
    (h0 : 0 < 2 * (z * (|t| * ∫ x, |x| ∂μ))) (v : V) (e : G.edgeSet) :
    1 / 2 ≤ (Measure.pi fun _ : G.edgeSet => μ).real
      {g | ∑ f with f ≠ e ∧ edgeCharacter f.val (Pi.mulSingle v (-1)) = -1, |g f| * |t| ≤
        2 * (z * (|t| * ∫ x, |x| ∂μ))} := by
  have hi (f : G.edgeSet) : Integrable (fun g : G.edgeSet → ℝ => |g f| * |t|)
      (Measure.pi fun _ => μ) :=
    (integrable_comp_eval (μ := fun _ : G.edgeSet => μ) (i := f) hμ.abs).mul_const _
  have he (f : G.edgeSet) : ∫ g : G.edgeSet → ℝ, |g f| ∂Measure.pi (fun _ => μ) = ∫ x, |x| ∂μ :=
    integral_comp_eval (μ := fun _ : G.edgeSet => μ) (i := f) (f := fun x : ℝ => |x|)
      hμ.abs.aestronglyMeasurable
  have hcard : (Finset.univ.filter fun f : G.edgeSet =>
      f ≠ e ∧ edgeCharacter f.val (Pi.mulSingle v (-1)) = -1).card ≤ z := by
    refine le_trans ?_ (hG v)
    rw [← card_incidenceFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val (fun f hf => ?_)
      Subtype.val_injective.injOn
    have h1 := (Finset.mem_filter.1 hf).2.2
    rw [edgeCharacter_mulSingle v f.val (G.not_isDiag_of_mem_edgeSet f.property)] at h1
    refine mem_incidenceFinset.2 ⟨f.property, by_contra fun h2 => ?_⟩
    simp [h2] at h1
  have h := measureReal_fun_le_ge_one_sub_of_integral_le (Measure.pi fun _ : G.edgeSet => μ)
    (integrable_finsetSum (Finset.univ.filter fun f : G.edgeSet =>
      f ≠ e ∧ edgeCharacter f.val (Pi.mulSingle v (-1)) = -1) fun f _ => hi f)
    (.of_forall fun g => Finset.sum_nonneg fun _ _ => by positivity) h0 (δ := 1 / 2) (by
      rw [integral_finsetSum _ fun f _ => hi f]
      simp only [integral_mul_const, he, Finset.sum_const, nsmul_eq_mul]
      have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hcard)
        (mul_nonneg (abs_nonneg t) (integral_nonneg fun x => abs_nonneg x : 0 ≤ ∫ x, |x| ∂μ))
      linarith)
  linarith

/-- **A lower bound for the fluctuations.** Let the couplings have a symmetric law with a finite
second moment, and let every vertex have at most the degree `z`. Then the variance of `log Z` is at
least `|E| / 16 Var (log (1 + sinh² (t g) / cosh² c))` with `c = 2 z |t| 𝔼 |g|`. -/
theorem card_mul_variance_le_variance_log_sum_exp_edgeCharacter [μ.IsNegInvariant]
    [DecidableRel G.Adj] (hμ : MemLp (fun x => x) 2 μ) {z : ℕ} (hG : ∀ v, G.degree v ≤ z) (t : ℝ) :
    G.edgeFinset.card * (1 / 16 * Var[fun u => log (1 + (sinh (t * u) /
      cosh (2 * (z * (|t| * ∫ x, |x| ∂μ)))) ^ 2); μ]) ≤
    Var[fun g : G.edgeSet → ℝ => log (∑ x : V → ℤˣ,
      exp (∑ e : G.edgeSet, g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ))));
        Measure.pi fun _ => μ] := by
  rcases (by positivity : 0 ≤ 2 * (z * (|t| * ∫ x, |x| ∂μ))).eq_or_lt with h0 | h0
  · -- There is no edge, or the energy is zero.
    have h1 : (G.edgeFinset.card : ℝ) = 0 ∨ ∀ᵐ x ∂μ, t * x = 0 := by
      rcases mul_eq_zero.1 ((mul_eq_zero.1 h0.symm).resolve_left two_ne_zero) with hz | h
      · have h2 := two_mul_card_edgeFinset_le_card_mul hG
        rw [Nat.cast_eq_zero.1 hz, mul_zero] at h2
        exact .inl (by exact_mod_cast (by omega : G.edgeFinset.card = 0))
      · refine .inr ?_
        rcases mul_eq_zero.1 h with ht | hm
        · simp [abs_eq_zero.1 ht]
        · filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg x)
            (hμ.integrable one_le_two).abs).1 hm] with x hx
          rw [abs_eq_zero.1 hx, mul_zero]
    rcases h1 with h1 | h1
    · rw [h1, zero_mul]
      exact variance_nonneg _ _
    · rw [variance_congr (Y := 0) (h1.mono fun x hx => by simp [hx]), variance_zero]
      simp
  · let v (e : G.edgeSet) : V := (Quot.out e.val).1
    have hv (e : G.edgeSet) : edgeCharacter e.val (Pi.mulSingle (v e) (-1)) = -1 := by
      rw [edgeCharacter_mulSingle _ _ (G.not_isDiag_of_mem_edgeSet e.property),
        ite_eq_left (Sym2.out_fst_mem e.val)]
    have h := sum_variance_le_variance_log_integral_exp_sum_mul
      (η := (Measure.count : Measure (V → ℤˣ))) (μ := fun _ : G.edgeSet => μ)
      (a := fun (e : G.edgeSet) x => t * ((edgeCharacter e.val x : ℤ) : ℝ)) (A := fun _ => |t|)
      (t := fun _ => t) (T := fun e x => Pi.mulSingle (v e) (-1) * x)
      (s := fun e f => edgeCharacter f.val (Pi.mulSingle (v e) (-1)))
      (c := fun _ => 2 * (z * (|t| * ∫ x, |x| ∂μ))) (p := fun _ => 1 / 2)
      (fun e => measurable_of_finite _)
      (fun e x => by rw [abs_mul, abs_unit_intCast, mul_one]) (fun _ => hμ)
      (fun e x => by rcases Int.units_eq_one_or (edgeCharacter e.val x) with h | h <;> simp [h])
      (fun e => measurePreserving_mul_left _ _) hv
      (fun e f x => by rw [map_mul]; push_cast; ring) (fun _ => by norm_num)
      (fun e => half_le_measureReal_sum_incident (hμ.integrable one_le_two) hG h0 (v e) e)
    simp only [integral_count, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← G.edgeFinset_card] at h
    norm_num at h ⊢
    exact h

/-- **The constant in the lower bound is positive** if the strength is not zero and the absolute
value of a coupling is not almost surely constant. -/
theorem variance_log_one_add_pos (hμ : MemLp (fun x => x) 2 μ)
    (hne : ∀ r : ℝ, ¬ ∀ᵐ x ∂μ, |x| = r) {t : ℝ} (ht : t ≠ 0) (c : ℝ) :
    0 < Var[fun u => log (1 + (sinh (t * u) / cosh c) ^ 2); μ] := by
  have hm : AEStronglyMeasurable (fun u => log (1 + (sinh (t * u) / cosh c) ^ 2)) μ :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have h2 : MemLp (fun u => log (1 + (sinh (t * u) / cosh c) ^ 2)) 2 μ := by
    refine (hμ.const_mul (2 * t)).mono hm (.of_forall fun u => ?_)
    have h1 : (sinh (t * u) / cosh c) ^ 2 ≤ sinh (t * u) ^ 2 := by
      rw [div_pow]
      exact div_le_self (sq_nonneg _) (one_le_pow₀ (one_le_cosh c))
    rw [norm_of_nonneg (log_nonneg (by simpa using by positivity))]
    simp only [Real.norm_eq_abs, mul_assoc, abs_mul (2 : ℝ), abs_two]
    calc log (1 + (sinh (t * u) / cosh c) ^ 2) ≤ log (cosh (t * u) ^ 2) :=
          log_le_log (by positivity) (by rw [cosh_sq]; linarith)
      _ = 2 * log (cosh (t * u)) := by rw [log_pow]; norm_num
      _ ≤ 2 * |t * u| := by gcongr; exact log_cosh_le_abs _
  refine (variance_nonneg _ _).lt_of_ne' fun h => ?_
  refine hne (arsinh (cosh c * √(exp (∫ u, log (1 + (sinh (t * u) / cosh c) ^ 2) ∂μ) - 1)) / |t|) ?_
  have h3 := h2.ofReal_variance_eq
  rw [h, ENNReal.ofReal_zero, eq_comm, evariance_eq_zero_iff hm.aemeasurable] at h3
  filter_upwards [h3] with x hx
  have h4 : cosh c * √((sinh (t * x) / cosh c) ^ 2) = sinh |t * x| := by
    simp only [sqrt_sq_eq_abs, abs_div, abs_of_pos (cosh_pos c), abs_sinh]
    exact mul_div_cancel₀ _ (cosh_pos c).ne'
  rw [← hx, exp_log (by positivity), add_sub_cancel_left, h4]
  rw [arsinh_sinh, abs_mul, mul_div_cancel_left₀ _ (abs_ne_zero.2 ht)]

end SpinGlasses
