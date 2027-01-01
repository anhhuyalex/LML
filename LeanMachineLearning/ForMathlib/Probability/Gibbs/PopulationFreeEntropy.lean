/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiMixture
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# The free entropy of a population, and why its stationary points solve the cavity recursion

On a sparse random graph the cavity method writes the free entropy as a functional of the law `Q`
of the cavity messages (Krzakala–Zdeborová, Section 4.3.2):
`Φ(Q) = E log Z_site - (c / 2) E log Z_link`, where a site has a random degree `n ∼ P` of mean
`c` and `n` i.i.d. messages of law `Q`, and a link joins two such messages.

The only property of the model which is needed is that a site can be peeled one neighbour at a
time: `F (n + 1) ω (x, y) = g n ω y + K x (f n ω y)`, where `F n` is the log partition function
of a site with `n` neighbours, `K` that of a link, and `f n` is the message sent by a site which
has `n` other neighbours. Then the derivative of `Φ` along `(1 - ε) Q + ε Q'` is
`c ∫∫ K d(Q' - Q) d(TQ - Q)`, where `TQ` is the law of the message produced from `Q`. In
particular every solution `TQ = Q` of the cavity recursion is a stationary point.

## Main definitions

* `MeasureTheory.populationFreeEntropy`: the functional `Φ`.

## Main results

* `MeasureTheory.hasDerivWithinAt_populationFreeEntropy`: the derivative of `Φ`;
* `MeasureTheory.hasDerivWithinAt_populationFreeEntropy_excess`: the same in terms of the law of
  the new messages, for the excess degree law;
* `MeasureTheory.integral_kernel_sub_eq_of_stationary`: what stationarity says about the kernel.
-/

@[expose] public section

open Filter Finset Set Function
open scoped Topology ENNReal

namespace MeasureTheory

section FreeEntropy

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- **The free entropy of a population** of messages of law `Q`: a site has `n ∼ P` neighbours
and a randomness `ω ∼ ρ` (its field), with log partition function `F n ω`, and a link has log
partition function `K`. -/
noncomputable def populationFreeEntropy (P : Measure ℕ) (ρ : Measure Ω)
    (F : (n : ℕ) → Ω → (Fin n → X) → ℝ) (K : X → X → ℝ) (Q : Measure X) : ℝ :=
  (∫ n, ∫ ω, ∫ y, F n ω y ∂Measure.pi (fun _ => Q) ∂ρ ∂P) -
    (∫ n, (n : ℝ) ∂P) / 2 * ∫ x, ∫ x', K x x' ∂Q ∂Q

theorem populationFreeEntropy_def (P : Measure ℕ) (ρ : Measure Ω)
    (F : (n : ℕ) → Ω → (Fin n → X) → ℝ) (K : X → X → ℝ) (Q : Measure X) :
    populationFreeEntropy P ρ F K Q =
      (∫ n, ∫ ω, ∫ y, F n ω y ∂Measure.pi (fun _ => Q) ∂ρ ∂P) -
        (∫ n, (n : ℝ) ∂P) / 2 * ∫ x, ∫ x', K x x' ∂Q ∂Q := rfl

variable {P : Measure ℕ} [IsProbabilityMeasure P] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {F : (n : ℕ) → Ω → (Fin n → X) → ℝ} {K : X → X → ℝ} {f : (n : ℕ) → Ω → (Fin n → X) → X}
  {g : (n : ℕ) → Ω → (Fin n → X) → ℝ}
  {Q Q' : Measure X} [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']

/-- The derivative of the link term. -/
private theorem hasDerivWithinAt_integral_mixture_mixture
    (hK : Measurable (uncurry K)) {B : ℝ} (hB : ∀ x x', |K x x'| ≤ B)
    (hsymm : ∀ x x', K x x' = K x' x) :
    HasDerivWithinAt
      (fun ε => ∫ x, ∫ x', K x x' ∂(ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q')
        ∂(ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q'))
      (2 * ∫ x', ((∫ x, K x x' ∂Q') - ∫ x, K x x' ∂Q) ∂Q) (Icc 0 1) 0 := by
  have hKx : ∀ x, Measurable (K x) := fun x => hK.comp measurable_prodMk_left
  have hint : ∀ (ν : Measure X) [IsProbabilityMeasure ν] x, Integrable (K x) ν := fun ν _ x =>
    integrable_of_measurable_bound (hKx x) (hB x)
  have hout : ∀ (ν ν' : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'],
      Integrable (fun x => ∫ x', K x x' ∂ν) ν' := fun ν ν' _ _ =>
    integrable_of_measurable_bound (hK.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
      fun x => abs_integral_le_of_forall_abs_le ν (hB x)
  set a := fun x => ∫ x', K x x' ∂Q with ha
  set b := fun x => ∫ x', K x x' ∂Q' with hb
  have hκ : (fun x' => (∫ x, K x x' ∂Q') - ∫ x, K x x' ∂Q) = fun x => b x - a x :=
    funext fun x => by simp only [ha, hb, hsymm _ x]
  have hswap : ∫ x, a x ∂Q' = ∫ x, b x ∂Q := by
    rw [ha, hb, integral_integral_swap]
    · simp only [hsymm]
    · exact .of_bound hK.aestronglyMeasurable B
        (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hB _ _))
  set L := fun ε : ℝ => (∫ x, a x ∂Q) + 2 * ε * ((∫ x, b x ∂Q) - ∫ x, a x ∂Q) +
    ε ^ 2 * (((∫ x, b x ∂Q') - ∫ x, a x ∂Q') - ((∫ x, b x ∂Q) - ∫ x, a x ∂Q)) with hL
  have hd : HasDerivAt L (2 * ((∫ x, b x ∂Q) - ∫ x, a x ∂Q)) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => ε) 1 0 := hasDerivAt_id 0
    have h := HasDerivAt.const_add (∫ x, a x ∂Q)
      (HasDerivAt.mul_const (HasDerivAt.const_mul (2 : ℝ) h1) ((∫ x, b x ∂Q) - ∫ x, a x ∂Q))
    have h' := HasDerivAt.mul_const (hasDerivAt_pow 2 (0 : ℝ))
      (((∫ x, b x ∂Q') - ∫ x, a x ∂Q') - ((∫ x, b x ∂Q) - ∫ x, a x ∂Q))
    exact HasDerivAt.congr_deriv (HasDerivAt.add h h') (by simp)
  have heq : ∀ ε ∈ Icc (0 : ℝ) 1,
      (∫ x, ∫ x', K x x' ∂(ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q')
        ∂(ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q')) = L ε := fun ε hε => by
    have hin : (fun x => ∫ x', K x x' ∂(ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q')) =
        fun x => a x + ε * (b x - a x) := funext fun x =>
      integral_mixture hε (hint Q x) (hint Q' x)
    have haQ : Integrable a Q := hout Q Q
    have haQ' : Integrable a Q' := hout Q Q'
    have hbQ : Integrable b Q := hout Q' Q
    have hbQ' : Integrable b Q' := hout Q' Q'
    have hsum : ∀ ν : Measure X, Integrable a ν → Integrable b ν →
        (∫ x, (a x + ε * (b x - a x)) ∂ν) =
          (∫ x, a x ∂ν) + ε * ((∫ x, b x ∂ν) - ∫ x, a x ∂ν) := fun ν h1 h2 => by
      have h3 : Integrable (fun x => ε * (b x - a x)) ν := (h2.sub h1).const_mul ε
      rw [integral_add h1 h3, integral_const_mul, integral_sub h2 h1]
    have hmix : ∀ ν : Measure X, Integrable a ν → Integrable b ν →
        Integrable (fun x => a x + ε * (b x - a x)) ν := fun ν h1 h2 =>
      h1.add ((h2.sub h1).const_mul ε)
    rw [hin, integral_mixture hε (hmix Q haQ hbQ) (hmix Q' haQ' hbQ'), hsum Q haQ hbQ,
      hsum Q' haQ' hbQ', hswap]
    simp only [hL, hswap]
    ring
  rw [hκ, integral_sub (hout Q' Q) (hout Q Q)]
  exact hd.hasDerivWithinAt.congr heq (heq 0 (left_mem_Icc.2 zero_le_one))

/-- The change `κ x' = ∫ K x x' d(Q' - Q)` of the mean of a kernel bounded by `B` is measurable and
bounded by `2 B`. -/
private theorem measurable_and_abs_kernel_change_le (hK : Measurable (uncurry K)) {B : ℝ}
    (hB : ∀ x x', |K x x'| ≤ B) :
    Measurable (fun x' => (∫ x, K x x' ∂Q') - ∫ x, K x x' ∂Q) ∧
      ∀ x', |(∫ x, K x x' ∂Q') - ∫ x, K x x' ∂Q| ≤ 2 * B :=
  ⟨(hK.stronglyMeasurable.integral_prod_left' (μ := Q')).measurable.sub
      (hK.stronglyMeasurable.integral_prod_left' (μ := Q)).measurable, fun x' =>
    (abs_sub _ _).trans ((add_le_add (abs_integral_le_of_forall_abs_le Q' fun x => hB x x')
      (abs_integral_le_of_forall_abs_le Q fun x => hB x x')).trans_eq (two_mul B).symm)⟩

/-- The site term for a given number `n` of neighbours and a given field: its derivative at
`ε = 0`, and its Lipschitz bound. -/
private theorem hasDerivWithinAt_and_abs_site_sub_le {F g : (n : ℕ) → (Fin n → X) → ℝ}
    {f : (n : ℕ) → (Fin n → X) → X} (hF : ∀ n, Measurable (F n))
    (hpeel : ∀ n (i : Fin (n + 1)) x y, F (n + 1) (i.insertNth x y) = g n y + K x (f n y))
    (hK : Measurable (uncurry K)) {B : ℝ} (hB : ∀ x x', |K x x'| ≤ B) {A : ℕ → ℝ}
    (hFA : ∀ n y, |F n y| ≤ A n) (n : ℕ) :
    HasDerivWithinAt (fun ε : ℝ => ∫ y, F n y
        ∂Measure.pi fun _ => ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q')
      (n * ∫ y, ((∫ x, K x (f (n - 1) y) ∂Q') - ∫ x, K x (f (n - 1) y) ∂Q)
        ∂Measure.pi fun _ : Fin (n - 1) => Q) (Icc 0 1) 0 ∧
      ∀ ε ∈ Icc (0 : ℝ) 1, |(∫ y, F n y
          ∂Measure.pi fun _ => ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q') -
        ∫ y, F n y ∂Measure.pi fun _ => Q| ≤ 2 * B * n * |ε| := by
  cases n with
  | zero =>
    have h (ν : Fin 0 → Measure X) : ν = fun _ => Q := Subsingleton.elim _ _
    simp only [h (fun _ => ENNReal.ofReal (1 - _) • Q + _), Nat.cast_zero, zero_mul, sub_self,
      abs_zero, mul_zero, le_refl, implies_true, and_true]
    exact hasDerivWithinAt_const _ _ _
  | succ n =>
    -- the change in one coordinate of a site only involves the link
    have hsite (k : Fin (n + 1)) y : (∫ x, F (n + 1) (k.insertNth x y) ∂Q') -
        ∫ x, F (n + 1) (k.insertNth x y) ∂Q =
          (∫ x, K x (f n y) ∂Q') - ∫ x, K x (f n y) ∂Q := by
      have hi (ν : Measure X) [IsProbabilityMeasure ν] : Integrable (fun x => K x (f n y)) ν :=
        .of_bound (hK.comp measurable_prodMk_right).aestronglyMeasurable B
          (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hB _ _))
      simp only [hpeel]
      rw [integral_add (integrable_const _) (hi Q'), integral_add (integrable_const _) (hi Q)]
      simp
    refine ⟨(hasDerivWithinAt_integral_pi_mixture (hF (n + 1)) (hFA _)).congr_deriv ?_,
      fun ε hε => ?_⟩
    · simp only [hsite, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
    · have h := abs_integral_pi_piecewise_sub_le (Q := Q) (Q' := Q') hε (hF (n + 1)) (hFA _)
        (C := 2 * B) (fun i y => (hsite i y).symm ▸ (measurable_and_abs_kernel_change_le hK hB).2 _)
        univ
      rw [Finset.piecewise_univ, card_univ, Fintype.card_fin] at h
      rw [abs_of_nonneg hε.1]
      exact h.trans_eq (by ring)

/-- **The derivative of the free entropy of a population** along `(1 - ε) Q + ε Q'`. -/
theorem hasDerivWithinAt_populationFreeEntropy
    (hF : ∀ n, Measurable (uncurry (F n)))
    (hpeel : ∀ n ω (i : Fin (n + 1)) x y,
      F (n + 1) ω (i.insertNth x y) = g n ω y + K x (f n ω y))
    (hK : Measurable (uncurry K)) {B : ℝ} (hB : ∀ x x', |K x x'| ≤ B)
    (hsymm : ∀ x x', K x x' = K x' x)
    {A : Ω → ℝ} (hA : Integrable A ρ) {C : ℝ} (hFA : ∀ n ω y, |F n ω y| ≤ A ω + C * n)
    (hP : Integrable (fun n : ℕ => (n : ℝ)) P) :
    HasDerivWithinAt
      (fun ε => populationFreeEntropy P ρ F K
        (ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q'))
      ((∫ n, (n : ℝ) * ∫ ω, ∫ y, ((∫ x, K x (f (n - 1) ω y) ∂Q') - ∫ x, K x (f (n - 1) ω y) ∂Q)
          ∂Measure.pi (fun _ : Fin (n - 1) => Q) ∂ρ ∂P) -
        (∫ n, (n : ℝ) ∂P) * ∫ x', ((∫ x, K x x' ∂Q') - ∫ x, K x x' ∂Q) ∂Q)
      (Icc 0 1) 0 := by
  set Φ : ℕ → ℝ → Ω → ℝ := fun n ε ω => ∫ y, F n ω y
    ∂Measure.pi (fun _ : Fin n => ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q') with hΦ
  have hsite n ω := hasDerivWithinAt_and_abs_site_sub_le (Q := Q) (Q' := Q')
    (fun n => (hF n).comp measurable_prodMk_left) (fun n => hpeel n ω) hK hB
    (fun n => hFA n ω) n
  have hΦ0 n ω : Φ n 0 ω = ∫ y, F n ω y ∂Measure.pi fun _ => Q := by simp [hΦ]
  -- every term is integrable by the growth of `F`
  have hΦB n (ε : ℝ) (hε : ε ∈ Icc (0 : ℝ) 1) ω : |Φ n ε ω| ≤ A ω + C * n := by
    have := TauCeti.MeasureTheory.isProbabilityMeasure_ofReal_smul_add_ofReal_smul
      hε.1 hε.2 Q Q'
    exact abs_integral_le_of_forall_abs_le _ (hFA n ω)
  have hΦi n (ε : ℝ) (hε : ε ∈ Icc (0 : ℝ) 1) : Integrable (Φ n ε) ρ := by
    have := TauCeti.MeasureTheory.isProbabilityMeasure_ofReal_smul_add_ofReal_smul
      hε.1 hε.2 Q Q'
    exact (hA.add (integrable_const (C * n))).mono' ((hF n).stronglyMeasurable.integral_prod_right'
      (ν := Measure.pi fun _ : Fin n => _)).aestronglyMeasurable
        (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hΦB n ε hε ω))
  have hΦP (ε : ℝ) (hε : ε ∈ Icc (0 : ℝ) 1) : Integrable (fun n => ∫ ω, Φ n ε ω ∂ρ) P := by
    refine ((integrable_const (∫ ω, A ω ∂ρ)).add (hP.const_mul C)).mono'
      Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun n => ?_)
    refine (norm_integral_le_of_norm_le (hA.add (integrable_const (C * n)))
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hΦB n ε hε ω))).trans_eq ?_
    rw [integral_add' hA (integrable_const _)]
    simp
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hlip n (ε : ℝ) (hε : ε ∈ Icc (0 : ℝ) 1) ω : ‖Φ n ε ω - Φ n 0 ω‖ ≤ 2 * B * n * ‖ε - 0‖ := by
    rw [hΦ0, sub_zero]
    exact (hsite n ω).2 ε hε
  -- the site term: differentiate under the integrals over the field and over the degree
  have hsiteD : HasDerivWithinAt (fun ε => ∫ n, ∫ ω, Φ n ε ω ∂ρ ∂P) (∫ n, ∫ ω, (n : ℝ) *
      ∫ y, ((∫ x, K x (f (n - 1) ω y) ∂Q') - ∫ x, K x (f (n - 1) ω y) ∂Q)
        ∂Measure.pi (fun _ : Fin (n - 1) => Q) ∂ρ ∂P) (Icc 0 1) 0 := by
    refine hasDerivWithinAt_integral_of_dominated_loc_of_lip
      (bound := fun n : ℕ => 2 * B * n) (eventually_nhdsWithin_of_forall hΦP) (hΦP 0 h0)
      (eventually_nhdsWithin_of_forall fun ε hε => ae_of_all _ fun n => ?_)
      (hP.const_mul (2 * B)) (ae_of_all _ fun n =>
        hasDerivWithinAt_integral_of_dominated_loc_of_lip (bound := fun _ => 2 * B * n)
          (eventually_nhdsWithin_of_forall (hΦi n)) (hΦi n 0 h0)
          (eventually_nhdsWithin_of_forall fun ε hε => ae_of_all _ (hlip n ε hε))
          (integrable_const _) (ae_of_all _ fun ω => (hsite n ω).1))
    rw [← integral_sub (hΦi n ε hε) (hΦi n 0 h0)]
    exact abs_integral_le_of_forall_abs_le ρ (hlip n ε hε)
  refine (hsiteD.sub ((hasDerivWithinAt_integral_mixture_mixture (Q := Q) (Q' := Q') hK hB
    hsymm).const_mul ((∫ n, (n : ℝ) ∂P) / 2))).congr_deriv ?_
  simp only [integral_const_mul]
  ring

/-- The message of a site as a function of its degree, its field and the messages it receives. -/
private theorem measurable_message (hf : ∀ n, Measurable (uncurry (f n))) :
    Measurable fun p : (ℕ × Ω) × (ℕ → X) => f p.1.1 p.1.2 fun i => p.2 i := by
  have h : Measurable fun q : ℕ × (Ω × (ℕ → X)) => f q.1 q.2.1 fun i => q.2.2 i :=
    measurable_from_prod_countable_right fun n => (hf n).comp <|
      measurable_fst.prodMk <| Measurable.of_eval fun i =>
        (measurable_pi_apply (i : ℕ)).comp measurable_snd
  exact h.comp (by fun_prop : Measurable fun p : (ℕ × Ω) × (ℕ → X) => (p.1.1, (p.1.2, p.2)))

/-- **Stationarity and the cavity recursion.** Let `Pe` be the excess degree law of `P`, that is,
the law of the number of other neighbours of the end of a link. Then the derivative of the free
entropy along `(1 - ε) Q + ε Q'` is `c ∫ κ d(TQ - Q)`, where `c` is the mean degree,
`κ x' = ∫ K x x' d(Q' - Q)` and `TQ` is the law of the message of a site with `n ∼ Pe` other
neighbours whose messages have law `Q`. -/
theorem hasDerivWithinAt_populationFreeEntropy_excess
    (hF : ∀ n, Measurable (uncurry (F n))) (hf : ∀ n, Measurable (uncurry (f n)))
    (hpeel : ∀ n ω (i : Fin (n + 1)) x y,
      F (n + 1) ω (i.insertNth x y) = g n ω y + K x (f n ω y))
    (hK : Measurable (uncurry K)) {B : ℝ} (hB : ∀ x x', |K x x'| ≤ B)
    (hsymm : ∀ x x', K x x' = K x' x)
    {A : Ω → ℝ} (hA : Integrable A ρ) {C : ℝ} (hFA : ∀ n ω y, |F n ω y| ≤ A ω + C * n)
    (hP : Integrable (fun n : ℕ => (n : ℝ)) P) (Pe : Measure ℕ) [IsProbabilityMeasure Pe]
    (hPe : ∀ G : ℕ → ℝ, (∃ M, ∀ n, |G n| ≤ M) →
      ∫ n, (n : ℝ) * G (n - 1) ∂P = (∫ n, (n : ℝ) ∂P) * ∫ n, G n ∂Pe) :
    HasDerivWithinAt
      (fun ε => populationFreeEntropy P ρ F K
        (ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q'))
      ((∫ n, (n : ℝ) ∂P) *
        ((∫ x', ((∫ x, K x x' ∂Q') - ∫ x, K x x' ∂Q)
            ∂((Pe.prod ρ).prod (Measure.infinitePi fun _ : ℕ => Q)).map
              (fun p => f p.1.1 p.1.2 fun i => p.2 i)) -
          ∫ x', ((∫ x, K x x' ∂Q') - ∫ x, K x x' ∂Q) ∂Q))
      (Icc 0 1) 0 := by
  set κ : X → ℝ := fun x' => (∫ x, K x x' ∂Q') - ∫ x, K x x' ∂Q with hκ
  obtain ⟨hκm, hκB⟩ : Measurable κ ∧ ∀ x', |κ x'| ≤ 2 * B :=
    measurable_and_abs_kernel_change_le hK hB
  have hT := measurable_message hf
  set G : ℕ → ℝ := fun n => ∫ ω, ∫ y, κ (f n ω y) ∂Measure.pi (fun _ : Fin n => Q) ∂ρ with hG
  have hGB : ∀ n, |G n| ≤ 2 * B := fun n => abs_integral_le_of_forall_abs_le ρ fun ω =>
    abs_integral_le_of_forall_abs_le _ fun y => hκB _
  have hmap : ∫ x', κ x' ∂((Pe.prod ρ).prod (Measure.infinitePi fun _ : ℕ => Q)).map
      (fun p => f p.1.1 p.1.2 fun i => p.2 i) = ∫ n, G n ∂Pe := by
    have hint : Integrable (fun p : (ℕ × Ω) × (ℕ → X) => κ (f p.1.1 p.1.2 fun i => p.2 i))
        ((Pe.prod ρ).prod (Measure.infinitePi fun _ : ℕ => Q)) :=
      .of_bound (hκm.comp hT).aestronglyMeasurable (2 * B)
        (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hκB _))
    rw [integral_map hT.aemeasurable hκm.aestronglyMeasurable, integral_prod _ hint,
      integral_prod _ hint.integral_prod_left]
    refine integral_congr_ae (ae_of_all _ fun n => integral_congr_ae (ae_of_all _ fun ω => ?_))
    have h := Measure.measurePreserving_prefixMap Q n
    have hm : Measurable fun y => κ (f n ω y) := hκm.comp ((hf n).comp measurable_prodMk_left)
    change ∫ y, κ (f n ω fun i => y i) ∂Measure.infinitePi (fun _ : ℕ => Q) =
      ∫ y, κ (f n ω y) ∂Measure.pi fun _ : Fin n => Q
    rw [← h.map_eq, integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]
  refine (hasDerivWithinAt_populationFreeEntropy hF hpeel hK hB hsymm hA hFA hP).congr_deriv ?_
  rw [mul_sub, hmap, ← hPe G ⟨_, hGB⟩]

/-- **What stationarity says about the kernel**: if the free entropy is stationary at `Q` in the
direction of every point mass, the mean link term `∫ K x x' d(TQ - Q)(x')` does not depend on `x`,
where `TQ` is the law of the message produced from `Q`. -/
theorem integral_kernel_sub_eq_of_stationary
    (hF : ∀ n, Measurable (uncurry (F n))) (hf : ∀ n, Measurable (uncurry (f n)))
    (hpeel : ∀ n ω (i : Fin (n + 1)) x y,
      F (n + 1) ω (i.insertNth x y) = g n ω y + K x (f n ω y))
    (hK : Measurable (uncurry K)) {B : ℝ} (hB : ∀ x x', |K x x'| ≤ B)
    (hsymm : ∀ x x', K x x' = K x' x)
    {A : Ω → ℝ} (hA : Integrable A ρ) {C : ℝ} (hFA : ∀ n ω y, |F n ω y| ≤ A ω + C * n)
    (hP : Integrable (fun n : ℕ => (n : ℝ)) P) (hc : ∫ n, (n : ℝ) ∂P ≠ 0) (Pe : Measure ℕ)
    [IsProbabilityMeasure Pe] (hPe : ∀ G : ℕ → ℝ, (∃ M, ∀ n, |G n| ≤ M) →
      ∫ n, (n : ℝ) * G (n - 1) ∂P = (∫ n, (n : ℝ) ∂P) * ∫ n, G n ∂Pe)
    (hstat : ∀ x, HasDerivWithinAt
      (fun ε => populationFreeEntropy P ρ F K
        (ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Measure.dirac x)) 0 (Icc 0 1) 0)
    (x x₀ : X) :
    (∫ x', K x x' ∂((Pe.prod ρ).prod (Measure.infinitePi fun _ : ℕ => Q)).map
        (fun p => f p.1.1 p.1.2 fun i => p.2 i)) - ∫ x', K x x' ∂Q =
      (∫ x', K x₀ x' ∂((Pe.prod ρ).prod (Measure.infinitePi fun _ : ℕ => Q)).map
        (fun p => f p.1.1 p.1.2 fun i => p.2 i)) - ∫ x', K x₀ x' ∂Q := by
  set TQ := ((Pe.prod ρ).prod (Measure.infinitePi fun _ : ℕ => Q)).map
    (fun p => f p.1.1 p.1.2 fun i => p.2 i) with hTQ
  have : IsProbabilityMeasure TQ := by
    rw [hTQ]
    infer_instance
  have hKi (μ : Measure X) [IsProbabilityMeasure μ] (x : X) : Integrable (K x) μ :=
    integrable_of_measurable_bound (hK.comp measurable_prodMk_left) (hB x)
  have hki (μ : Measure X) [IsProbabilityMeasure μ] : Integrable (fun x' => ∫ x, K x x' ∂Q) μ :=
    integrable_of_measurable_bound (hK.stronglyMeasurable.integral_prod_left' (μ := Q)).measurable
      fun x' => abs_integral_le_of_forall_abs_le Q fun x => hB x x'
  have key (x : X) : (∫ x', K x x' ∂TQ) - ∫ x', K x x' ∂Q =
      (∫ x', ∫ x, K x x' ∂Q ∂TQ) - ∫ x', ∫ x, K x x' ∂Q ∂Q := by
    have h0 := (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)).eq_deriv _
      (hasDerivWithinAt_populationFreeEntropy_excess (Q' := Measure.dirac x) hF hf hpeel hK hB
        hsymm hA hFA hP Pe hPe) (hstat x)
    have hKy (y : X) : ∫ x, K x y ∂Measure.dirac x = K x y :=
      integral_dirac' _ _ (hK.comp measurable_prodMk_right).stronglyMeasurable
    have h1 := sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hc)
    simp only [hKy] at h1
    rw [integral_sub (hKi _ x) (hki _), integral_sub (hKi _ x) (hki _)] at h1
    linarith
  rw [key x, key x₀]

end FreeEntropy

end MeasureTheory
