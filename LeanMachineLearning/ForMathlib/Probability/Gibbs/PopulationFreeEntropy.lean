/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiMixture
public import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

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
  the new messages, for the excess degree law.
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
    .of_bound (hKx x).aestronglyMeasurable B
      (ae_of_all _ fun x' => (Real.norm_eq_abs _).trans_le (hB _ _))
  have hout : ∀ (ν ν' : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'],
      Integrable (fun x => ∫ x', K x x' ∂ν) ν' := fun ν ν' _ _ =>
    .of_bound (hK.stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable B
      (ae_of_all _ fun x => (norm_integral_le_of_norm_le_const
        (ae_of_all _ fun x' => (Real.norm_eq_abs _).trans_le (hB _ _))).trans_eq (by simp))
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

/-- **The derivative of the free entropy of a population** along `(1 - ε) Q + ε Q'`. -/
theorem hasDerivWithinAt_populationFreeEntropy
    (hF : ∀ n, Measurable (uncurry (F n))) (hf : ∀ n, Measurable (uncurry (f n)))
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
  have hB0 : 0 ≤ B := by
    have : Nonempty X := nonempty_of_isProbabilityMeasure Q
    exact (abs_nonneg _).trans (hB (Classical.arbitrary X) (Classical.arbitrary X))
  set R : ℝ → Measure X := fun ε => ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q' with hR
  set κ : X → ℝ := fun x' => (∫ x, K x x' ∂Q') - ∫ x, K x x' ∂Q with hκ
  have hKy : ∀ x', Measurable fun x => K x x' := fun x' => hK.comp measurable_prodMk_right
  have hKint : ∀ (ν : Measure X) [IsProbabilityMeasure ν] x', Integrable (fun x => K x x') ν :=
    fun ν _ x' => .of_bound (hKy x').aestronglyMeasurable B
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hB _ _))
  have hκB : ∀ x', |κ x'| ≤ 2 * B := fun x' => by
    have h : ∀ (ν : Measure X) [IsProbabilityMeasure ν], |∫ x, K x x' ∂ν| ≤ B := fun ν _ =>
      (norm_integral_le_of_norm_le_const (μ := ν)
        (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hB _ _))).trans_eq (by simp)
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (h Q') (h Q))
  have hκm : Measurable κ :=
    (hK.stronglyMeasurable.integral_prod_left' (μ := Q')).measurable.sub
      (hK.stronglyMeasurable.integral_prod_left' (μ := Q)).measurable
  have hFy : ∀ n ω, Measurable (F n ω) := fun n ω => (hF n).comp measurable_prodMk_left
  -- the change in one coordinate of a site only involves the link
  have hsite : ∀ n ω (k : Fin (n + 1)) y,
      (∫ x, F (n + 1) ω (k.insertNth x y) ∂Q') - ∫ x, F (n + 1) ω (k.insertNth x y) ∂Q =
        κ (f n ω y) := fun n ω k y => by
    simp only [hpeel, hκ]
    rw [integral_add (integrable_const _) (hKint Q' _),
      integral_add (integrable_const _) (hKint Q _)]
    simp
  have hRprob : ∀ ε ∈ Icc (0 : ℝ) 1, IsProbabilityMeasure (R ε) := fun ε hε =>
    isProbabilityMeasure_mixture hε
  set Φ : ℕ → ℝ → Ω → ℝ := fun n ε ω => ∫ y, F n ω y ∂Measure.pi (fun _ : Fin n => R ε) with hΦ
  have hR0 : R 0 = Q := by simp [hR]
  -- every term is bounded by the growth of `F`
  have hΦB : ∀ n, ∀ ε ∈ Icc (0 : ℝ) 1, ∀ ω, |Φ n ε ω| ≤ A ω + C * n := fun n ε hε ω => by
    have := hRprob ε hε
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun y =>
      (Real.norm_eq_abs _).trans_le (hFA n ω y))).trans_eq (by simp)
  have hΦm : ∀ n, ∀ ε ∈ Icc (0 : ℝ) 1, AEStronglyMeasurable (Φ n ε) ρ := fun n ε hε => by
    have := hRprob ε hε
    exact ((hF n).stronglyMeasurable.integral_prod_right'
      (ν := Measure.pi fun _ : Fin n => R ε)).aestronglyMeasurable
  have hΦi : ∀ n, ∀ ε ∈ Icc (0 : ℝ) 1, Integrable (Φ n ε) ρ := fun n ε hε =>
    (hA.add (integrable_const (C * n))).mono' (hΦm n ε hε)
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hΦB n ε hε ω))
  have hsite_int : ∀ ε ∈ Icc (0 : ℝ) 1, Integrable (fun n => ∫ ω, Φ n ε ω ∂ρ) P := fun ε hε => by
    refine ((integrable_const (∫ ω, A ω ∂ρ)).add (hP.const_mul C)).mono'
      Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun n => ?_)
    refine (norm_integral_le_of_norm_le (hA.add (integrable_const (C * n)))
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hΦB n ε hε ω))).trans_eq ?_
    rw [integral_add' hA (integrable_const _)]
    simp
  -- the site term
  set D : ℕ → ℝ := fun n => (n : ℝ) * ∫ ω, ∫ y, κ (f (n - 1) ω y)
    ∂Measure.pi (fun _ : Fin (n - 1) => Q) ∂ρ with hD
  have hbound : ∀ n, ∀ ε ∈ Icc (0 : ℝ) 1, ∀ ω, |Φ n ε ω - Φ n 0 ω| ≤ ε * (2 * B) * n := by
    intro n ε hε ω
    cases n with
    | zero =>
      have : Φ 0 ε ω = Φ 0 0 ω := by
        have h : ∀ ν : Fin 0 → Measure X, Measure.pi ν = Measure.dirac fun i => i.elim0 :=
          fun ν => by
            rw [Measure.pi_of_empty]
            exact congrArg _ (Subsingleton.elim _ _)
        simp only [hΦ, h]
      simp [this]
    | succ n =>
      have h := abs_integral_pi_piecewise_sub_le (Q := Q) (Q' := Q') hε (hFy (n + 1) ω)
        (B := A ω + C * (n + 1 : ℕ)) (C := 2 * B) (hFA _ ω)
        (fun i y => (hsite n ω i y).symm ▸ hκB _) univ
      rw [Finset.piecewise_univ, card_univ, Fintype.card_fin] at h
      simpa only [hΦ, hR0] using h
  have hlim : ∀ n ω, Tendsto (fun ε => (Φ n ε ω - Φ n 0 ω) / ε) (𝓝[Icc (0 : ℝ) 1 \ {0}] 0)
      (𝓝 ((n : ℝ) * ∫ y, κ (f (n - 1) ω y) ∂Measure.pi (fun _ : Fin (n - 1) => Q))) := by
    intro n ω
    cases n with
    | zero =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have := hbound 0 ε hε.1 ω
      rw [Nat.cast_zero, mul_zero, abs_nonpos_iff] at this
      simp [this]
    | succ n =>
      have hfy : Measurable (f n ω) := (hf n).comp measurable_prodMk_left
      set h : (Fin n → X) → ℝ := fun y => κ (f n ω y) with hh
      have hhm : Measurable h := hκm.comp hfy
      have hhB : ∀ y, |h y| ≤ 2 * B := fun y => hκB _
      set I : Fin (n + 1) → ℝ → ℝ := fun k ε => ∫ y, h y ∂Measure.pi (fun j =>
        (Finset.Iio k).piecewise (fun _ => R ε) (fun _ => Q) (k.succAbove j)) with hIdef
      -- the earlier coordinates are barely mixed for small `ε`
      have hI : ∀ k, Tendsto (I k) (𝓝[Icc (0 : ℝ) 1 \ {0}] 0)
          (𝓝 (∫ y, h y ∂Measure.pi fun _ : Fin n => Q)) := fun k => by
        have hbd : ∀ ε ∈ Icc (0 : ℝ) 1,
            ‖I k ε - ∫ y, h y ∂Measure.pi fun _ : Fin n => Q‖ ≤ ε * (4 * B) * n := fun ε hε => by
          set S : Finset (Fin n) := univ.filter fun j => k.succAbove j < k with hS
          have hpw : (fun j => (Finset.Iio k).piecewise (fun _ => R ε) (fun _ => Q)
              (k.succAbove j)) = S.piecewise (fun _ => R ε) fun _ => Q := by
            funext j
            simp only [Finset.piecewise, hS, mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
          rw [Real.norm_eq_abs]
          simp only [hIdef, hpw]
          have h4 : (0 : ℝ) ≤ ε * (4 * B) := mul_nonneg hε.1 (by linarith)
          refine le_trans ?_ (mul_le_mul_of_nonneg_left
            (Nat.cast_le.2 (card_finset_fin_le S)) h4)
          cases n with
          | zero =>
            have : S.piecewise (fun _ => R ε) (fun _ => Q) = fun _ => Q :=
              funext fun j => j.elim0
            rw [this, sub_self, abs_zero]
            exact mul_nonneg h4 (Nat.cast_nonneg _)
          | succ m =>
            refine abs_integral_pi_piecewise_sub_le hε hhm hhB (fun i y => ?_) S
            have hb : ∀ (ν : Measure X) [IsProbabilityMeasure ν],
                |∫ x, h (i.insertNth x y) ∂ν| ≤ 2 * B := fun ν _ =>
              (norm_integral_le_of_norm_le_const (μ := ν)
                (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hhB _))).trans_eq (by simp)
            exact (abs_sub _ _).trans ((add_le_add (hb Q') (hb Q)).trans_eq (by ring))
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (g := fun ε => ε * (4 * B) * n)
          (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with ε hε using hbd ε hε.1
        · have : Tendsto (fun ε : ℝ => ε * (4 * B) * n) (𝓝 0) (𝓝 (0 * (4 * B) * n)) :=
            (tendsto_id.mul_const _).mul_const _
          rw [zero_mul, zero_mul] at this
          exact this.mono_left nhdsWithin_le_nhds
      have hsum : Tendsto (fun ε => ∑ k, I k ε) (𝓝[Icc (0 : ℝ) 1 \ {0}] 0)
          (𝓝 (((n + 1 : ℕ) : ℝ) * ∫ y, h y ∂Measure.pi fun _ : Fin n => Q)) := by
        have := tendsto_finsetSum univ fun k _ => hI k
        rwa [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : ε ≠ 0 := hε.2
      have h := integral_pi_mixture_sub (Q := Q) (Q' := Q') hε.1 (hFy (n + 1) ω)
        (B := A ω + C * (n + 1 : ℕ)) (hFA _ ω)
      simp only [hsite] at h
      simp only [hΦ, hR0]
      rw [eq_div_iff hε0, mul_comm]
      exact h.symm
  have hsiteD : HasDerivWithinAt (fun ε => ∫ n, ∫ ω, Φ n ε ω ∂ρ ∂P) (∫ n, D n ∂P)
      (Icc 0 1) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hmem : ∀ᶠ ε in 𝓝[Icc (0 : ℝ) 1 \ {0}] 0, ε ∈ Icc (0 : ℝ) 1 ∧ ε ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε using ⟨hε.1, hε.2⟩
    have hslope : ∀ n ε, ε ∈ Icc (0 : ℝ) 1 → ε ≠ 0 → ∀ ω,
        ‖(Φ n ε ω - Φ n 0 ω) / ε‖ ≤ 2 * B * n := fun n ε hε hε0 ω => by
      have hpos : 0 < ε := hε.1.lt_of_ne' hε0
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      exact (hbound n ε hε ω).trans_eq (by ring)
    set q : ℝ → ℕ → ℝ := fun ε n => ∫ ω, (Φ n ε ω - Φ n 0 ω) / ε ∂ρ with hq
    have hqlim : ∀ n, Tendsto (fun ε => q ε n) (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 (D n)) := by
      intro n
      have h := tendsto_integral_filter_of_dominated_convergence (μ := ρ)
        (F := fun ε ω => (Φ n ε ω - Φ n 0 ω) / ε) (fun _ => 2 * B * n)
        (hmem.mono fun ε hε => by
          simpa only [div_eq_mul_inv, Pi.sub_apply] using
            ((hΦm n ε hε.1).sub (hΦm n 0 h0)).mul_const ε⁻¹)
        (hmem.mono fun ε hε => ae_of_all _ (hslope n ε hε.1 hε.2)) (integrable_const _)
        (ae_of_all _ (hlim n))
      rwa [integral_const_mul] at h
    have h := tendsto_integral_filter_of_dominated_convergence (μ := P) (F := q)
      (fun n => 2 * B * n)
      (Eventually.of_forall fun ε => Measurable.of_discrete.aestronglyMeasurable)
      (hmem.mono fun ε hε => ae_of_all _ fun n =>
        (norm_integral_le_of_norm_le_const (ae_of_all _ (hslope n ε hε.1 hε.2))).trans_eq
          (by simp))
      (hP.const_mul (2 * B)) (ae_of_all _ hqlim)
    refine h.congr' (hmem.mono fun ε hε => ?_)
    rw [slope_def_field, sub_zero, ← integral_sub (hsite_int ε hε.1) (hsite_int 0 h0),
      ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun n => ?_)
    simp only [hq]
    rw [integral_div, integral_sub (hΦi n ε hε.1) (hΦi n 0 h0)]
  have hlink := hasDerivWithinAt_integral_mixture_mixture (Q := Q) (Q' := Q') hK hB hsymm
  have h := HasDerivWithinAt.sub hsiteD
    (HasDerivWithinAt.const_mul ((∫ n, (n : ℝ) ∂P) / 2) hlink)
  refine HasDerivWithinAt.congr_deriv h ?_
  simp only [hD, hκ]
  ring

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
  have : Nonempty X := nonempty_of_isProbabilityMeasure Q
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary X) (Classical.arbitrary X))
  set κ : X → ℝ := fun x' => (∫ x, K x x' ∂Q') - ∫ x, K x x' ∂Q with hκ
  have hκB : ∀ x', |κ x'| ≤ 2 * B := fun x' => by
    have h : ∀ (ν : Measure X) [IsProbabilityMeasure ν], |∫ x, K x x' ∂ν| ≤ B := fun ν _ =>
      (norm_integral_le_of_norm_le_const (μ := ν)
        (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hB _ _))).trans_eq (by simp)
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (h Q') (h Q))
  have hκm : Measurable κ :=
    (hK.stronglyMeasurable.integral_prod_left' (μ := Q')).measurable.sub
      (hK.stronglyMeasurable.integral_prod_left' (μ := Q)).measurable
  have hT : Measurable fun p : (ℕ × Ω) × (ℕ → X) => f p.1.1 p.1.2 fun i => p.2 i := by
    have h : Measurable fun q : ℕ × (Ω × (ℕ → X)) => f q.1 q.2.1 fun i => q.2.2 i :=
      measurable_from_prod_countable_right fun n => (hf n).comp <|
        measurable_fst.prodMk <| Measurable.of_eval fun i =>
          (measurable_pi_apply (i : ℕ)).comp measurable_snd
    exact h.comp (((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  set G : ℕ → ℝ := fun n => ∫ ω, ∫ y, κ (f n ω y) ∂Measure.pi (fun _ : Fin n => Q) ∂ρ with hG
  have hGB : ∀ n, |G n| ≤ 2 * B := fun n =>
    (norm_integral_le_of_norm_le_const (μ := ρ) (C := 2 * B) (ae_of_all _ fun ω =>
      (norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin n => Q) (C := 2 * B)
        (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hκB _))).trans_eq
        (by simp))).trans_eq (by simp)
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
  refine (hasDerivWithinAt_populationFreeEntropy hF hf hpeel hK hB hsymm hA hFA hP).congr_deriv ?_
  rw [mul_sub, hmap, ← hPe G ⟨_, hGB⟩]

end FreeEntropy

end MeasureTheory
