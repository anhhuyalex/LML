/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SignedToReal
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiSumDirac
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.RestrictPartition
public import LeanMachineLearning.ForMathlib.Probability.IdentDistribReplica
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.Basic

/-!
# The law of replica integrals against a random measure

Let `X` and `Y` be random measures on `ℝ × S` with the same law, with finitely many points `(x, s)`
such that `x > 1 / (k + 1)`, for every `k`. Then the integrals of functions of `n` points against
the `n`-th powers of `X` and of `Y`, restricted to `{x > 0}`, have the same joint law. The
statements hold for `[0, ∞]`-valued functions and for real functions. For real functions nothing is
assumed about integrability, since both integrals are zero when the function is not integrable.

## Main statements

* `ProbabilityTheory.IdentDistrib.lintegral_pi_restrict_pos`
* `ProbabilityTheory.IdentDistrib.integral_pi_restrict_pos`
* `ProbabilityTheory.lintegral_pi_restrict_pos_sum_dirac`: for a counting measure the integral is a
  sum over tuples of points.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- The open quadrant `{x > 0}` is exhausted by the sets `{x > 1/(k+1)}`. -/
theorem iUnion_Ioi_inv_succ_prod_univ {S : Type*} :
    (⋃ k : ℕ, Set.Ioi (1 / ((k : ℝ) + 1)) ×ˢ (Set.univ : Set S)) =
      Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set S) := by
  ext ⟨x, y⟩
  simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true]
  refine ⟨fun ⟨k, hk⟩ => lt_trans (by positivity) hk, fun hx => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx
  exact ⟨k, hk⟩

section IdentDistrib

variable {Ω Ω' S ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S]
  {P : Measure Ω} {Q : Measure Ω'} {X : Ω → Measure (ℝ × S)} {Y : Ω' → Measure (ℝ × S)}

/-- The joint law of replica integrals of nonnegative functions depends only on the law of the
random measure. The finiteness is assumed for one of the two random measures. -/
theorem IdentDistrib.lintegral_pi_restrict_pos (h : IdentDistrib X Y P Q)
    (hY : ∀ᵐ ω ∂Q, ∀ k : ℕ, Y ω (Set.Ioi (1 / ((k : ℝ) + 1)) ×ˢ Set.univ) < ∞)
    {J : ι → Type*} [∀ i, Fintype (J i)]
    {Φ : (i : ι) → (J i → ℝ × S) → ℝ≥0∞} (hΦ : ∀ i, Measurable (Φ i)) :
    IdentDistrib
      (fun ω i => ∫⁻ q, Φ i q
        ∂Measure.pi fun _ : J i => (X ω).restrict (Set.Ioi 0 ×ˢ Set.univ))
      (fun ω i => ∫⁻ q, Φ i q
        ∂Measure.pi fun _ : J i => (Y ω).restrict (Set.Ioi 0 ×ˢ Set.univ)) P Q := by
  have hC : ∀ k : ℕ, MeasurableSet (Set.Ioi (1 / ((k : ℝ) + 1)) ×ˢ (Set.univ : Set S)) :=
    fun k => measurableSet_Ioi.prod MeasurableSet.univ
  simpa only [iUnion_Ioi_inv_succ_prod_univ] using h.lintegral_pi_restrict hC
    (h.symm.ae_snd (measurableSet_forall_measure_lt_top hC) hY) hY hΦ

/-- The joint law of replica integrals of measurable real functions depends only on the law of the
random measure. No integrability is assumed. -/
theorem IdentDistrib.integral_pi_restrict_pos (h : IdentDistrib X Y P Q)
    (hY : ∀ᵐ ω ∂Q, ∀ k : ℕ, Y ω (Set.Ioi (1 / ((k : ℝ) + 1)) ×ˢ Set.univ) < ∞)
    {J : ι → Type*} [∀ i, Fintype (J i)]
    {G : (i : ι) → (J i → ℝ × S) → ℝ} (hG : ∀ i, Measurable (G i)) :
    IdentDistrib
      (fun ω i => ∫ q, G i q
        ∂Measure.pi fun _ : J i => (X ω).restrict (Set.Ioi 0 ×ˢ Set.univ))
      (fun ω i => ∫ q, G i q
        ∂Measure.pi fun _ : J i => (Y ω).restrict (Set.Ioi 0 ×ˢ Set.univ)) P Q := by
  have hid := h.lintegral_pi_restrict_pos hY (J := fun i : ι × Bool => J i.1)
    (Φ := fun i q => ENNReal.ofReal ((if i.2 then 1 else -1) * G i.1 q))
    fun i => ENNReal.measurable_ofReal.comp (measurable_const.mul (hG i.1))
  have hA : Measurable fun (v : ι × Bool → ℝ≥0∞) i => signedToReal (v (i, true)) (v (i, false)) :=
    measurable_pi_iff.2 fun i => measurable_signedToReal.comp (f := fun v : ι × Bool → ℝ≥0∞ =>
      (v (i, true), v (i, false))) (by fun_prop)
  simpa only [Function.comp_def, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul,
    ← integral_eq_signedToReal_lintegral _ (hG _)] using hid.comp hA

end IdentDistrib

/-- The replica integral against a counting measure `∑ₐ δ_{zₐ}` with positive first coordinates is
the sum over the replica tuples of points. -/
theorem lintegral_pi_restrict_pos_sum_dirac {S α J : Type*} [MeasurableSpace S] [Countable α]
    [Fintype J] (z : α → ℝ × S) (hz : ∀ a, 0 < (z a).1)
    (hfin : ∀ k : ℕ, Measure.sum (fun a => Measure.dirac (z a))
      (Set.Ioi (1 / ((k : ℝ) + 1)) ×ˢ Set.univ) < ∞)
    {Φ : (J → ℝ × S) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ q, Φ q ∂Measure.pi (fun _ : J =>
        (Measure.sum fun a => Measure.dirac (z a)).restrict (Set.Ioi 0 ×ˢ Set.univ)) =
      ∑' q : J → α, Φ fun j => z (q j) := by
  have hpos : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set S)) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  have hres : (Measure.sum fun a => Measure.dirac (z a)).restrict (Set.Ioi 0 ×ˢ Set.univ) =
      Measure.sum fun a => Measure.dirac (z a) :=
    Measure.restrict_eq_self_of_ae_mem <| Measure.ae_sum_iff.2 fun a =>
      (ae_dirac_iff hpos).2 ⟨hz a, trivial⟩
  have : SigmaFinite (Measure.sum fun a => Measure.dirac (z a)) := by
    rw [← hres, ← iUnion_Ioi_inv_succ_prod_univ]
    exact sigmaFinite_restrict_iUnion (fun k => measurableSet_Ioi.prod MeasurableSet.univ) hfin
  have : SigmaFinite (Measure.sum fun a => (1 : ℝ≥0∞) • Measure.dirac (z a)) := by simpa
  have h := Measure.pi_sum_smul_dirac (J := J) (fun _ (_ : α) => 1) fun _ => z
  simp only [one_smul, Finset.prod_const_one] at h
  rw [hres, h, lintegral_sum_measure]
  exact tsum_congr fun q => lintegral_dirac' _ hΦ

/-- Finite counts on every positive shell make the counting measure restricted to
positive masses sigma-finite, regardless of what happens at nonpositive points. -/
theorem sigmaFinite_poissonCountingMeasure_restrict_pos_of_shells
    {ι S : Type*} [MeasurableSpace S] (N : ι → ℕ) (X : ι → ℕ → ℝ × S)
    (hfin : ∀ k : ℕ, poissonCountingMeasure N X
      (Set.Ioi (1 / ((k : ℝ) + 1)) ×ˢ Set.univ) < ∞) :
    SigmaFinite ((poissonCountingMeasure N X).restrict
      (Set.Ioi 0 ×ˢ (Set.univ : Set S))) := by
  rw [← iUnion_Ioi_inv_succ_prod_univ]
  exact sigmaFinite_restrict_iUnion (fun k => measurableSet_Ioi.prod MeasurableSet.univ) hfin

end ProbabilityTheory
