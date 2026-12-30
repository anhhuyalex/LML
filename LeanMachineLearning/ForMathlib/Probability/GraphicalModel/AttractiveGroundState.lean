/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.AttractiveBethe
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Positivity.Finset

/-!
# Ground states of attractive binary models: threshold rounding and zero temperature

For a binary energy `∑ i, h i (x i) + ∑ e, c e (x (a e)) (x (b e))` whose pair costs are
submodular (`c false false + c true true ≤ c false true + c true false`, the *attractive* case) the
linear programming relaxation over locally consistent marginals is tight: rounding the marginals at
a common uniform threshold does not increase the expected energy. Consequently the Bethe
variational problem at inverse temperature `β` satisfies `sup Φ_Bethe / β → -min E`: at zero
temperature it finds the ground state on any graph (Krzakala–Zdeborová, Section 4.2).

## Main results

* `exists_energy_le_localCost`: threshold rounding.
* `SimpleGraph.sSup_betheValues_mem_Icc`, `SimpleGraph.tendsto_sSup_betheValues_div`: the zero
  temperature limit of the Bethe variational problem.

## References

* F. Krzakala and L. Zdeborová, *Statistical Physics Methods in Optimization and Machine
  Learning*, Section 4.2.
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology

variable {V E : Type*} [Fintype V] [Fintype E]

/-! ### Threshold rounding -/

/-- The integral over `[0, 1)` of a function of the threshold event `u < p`. -/
private lemma integral_threshold {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (f : Bool → ℝ) :
    ∫ u in Ico (0 : ℝ) 1, f (decide (u < p)) = f false + p * (f true - f false) := by
  have h (u : ℝ) : f (decide (u < p)) =
      f false + (Iio p).indicator (fun _ => f true - f false) u := by
    by_cases hu : u < p <;> simp [hu]
  have hI : Ico (0 : ℝ) 1 ∩ Iio p = Ico 0 p := by rw [Ico_inter_Iio, min_eq_right hp.2]
  simp only [h]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Iio),
    setIntegral_indicator measurableSet_Iio, hI]
  simp [hp.1]

private lemma integrable_threshold (p : ℝ) (f : Bool → ℝ) :
    IntegrableOn (fun u => f (decide (u < p))) (Ico (0 : ℝ) 1) := by
  have h : (fun u => f (decide (u < p))) =
      fun u => f false + (Iio p).indicator (fun _ => f true - f false) u := by
    funext u
    by_cases hu : u < p <;> simp [hu]
  rw [h]
  exact (integrable_const _).add ((integrable_const _).indicator measurableSet_Iio)

private lemma integral_threshold_pair {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (c : Bool → Bool → ℝ) :
    IntegrableOn (fun u => c (decide (u < p)) (decide (u < q))) (Ico (0 : ℝ) 1) ∧
      ∫ u in Ico (0 : ℝ) 1, c (decide (u < p)) (decide (u < q)) =
        c false false + p * (c true false - c false false) +
          q * (c false true - c false false) +
          min p q * (c true true - c true false - c false true + c false false) := by
  set Δ := c true true - c true false - c false true + c false false with hΔ
  have h (u : ℝ) : c (decide (u < p)) (decide (u < q)) =
      (c (decide (u < p)) false - c false false) + c false (decide (u < q)) +
        (fun b => if b then Δ else 0) (decide (u < min p q)) + 0 := by
    by_cases hu : u < p <;> by_cases hv : u < q <;> simp [hu, hv, hΔ]
    ring
  have i1 := integrable_threshold p fun b => c b false - c false false
  have i2 := integrable_threshold q fun b => c false b
  have i3 := integrable_threshold (min p q) fun b => if b then Δ else 0
  have i12 : IntegrableOn (fun u => (c (decide (u < p)) false - c false false) +
      c false (decide (u < q))) (Ico (0 : ℝ) 1) := i1.add i2
  simp only [h, add_zero]
  refine ⟨i12.add i3, ?_⟩
  have h1 := integral_threshold hp fun b => c b false - c false false
  have h2 := integral_threshold hq fun b => c false b
  have h3 := integral_threshold ⟨le_min hp.1 hq.1, min_le_of_left_le hp.2⟩
    fun b => if b then Δ else 0
  refine ((integral_add i12 i3).trans
    (congrArg₂ _ ((integral_add i1 i2).trans (congrArg₂ _ h1 h2)) h3)).trans ?_
  simp
  ring

/-- **Threshold rounding:** if the pair costs are submodular, then every family of locally
consistent marginals, `p i` the probability of `true` at the site `i` and `B e` the joint law on
the pair `(a e, b e)`, is matched or beaten by a configuration. -/
theorem exists_energy_le_localCost (a b : E → V) (h : V → Bool → ℝ) (c : E → Bool → Bool → ℝ)
    (hc : ∀ e, c e false false + c e true true ≤ c e false true + c e true false)
    {p : V → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {B : E → Bool → Bool → ℝ}
    (hB : ∀ e s t, 0 ≤ B e s t)
    (hrow : ∀ e, B e true true + B e true false = p (a e))
    (hcol : ∀ e, B e true true + B e false true = p (b e))
    (hsum : ∀ e, B e true true + B e true false + B e false true + B e false false = 1) :
    ∃ x : V → Bool, ∑ i, h i (x i) + ∑ e, c e (x (a e)) (x (b e)) ≤
      ∑ i, (p i * h i true + (1 - p i) * h i false) +
        ∑ e, ∑ s, ∑ t, B e s t * c e s t := by
  set F : ℝ → ℝ := fun u => ∑ i, h i (decide (u < p i)) +
    ∑ e, c e (decide (u < p (a e))) (decide (u < p (b e))) with hF
  have : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := ⟨by simp⟩
  have hi1 (i : V) := integrable_threshold (p i) (h i)
  have hi2 (e : E) := (integral_threshold_pair (hp (a e)) (hp (b e)) (c e)).1
  have hFi : IntegrableOn F (Ico (0 : ℝ) 1) :=
    (integrable_finsetSum _ fun i _ => hi1 i).add (integrable_finsetSum _ fun e _ => hi2 e)
  obtain ⟨u, hu⟩ := exists_le_integral hFi
  refine ⟨fun i => decide (u < p i), hu.trans ?_⟩
  rw [hF, integral_add (integrable_finsetSum _ fun i _ => hi1 i)
    (integrable_finsetSum _ fun e _ => hi2 e), integral_finsetSum _ fun i _ => hi1 i,
    integral_finsetSum _ fun e _ => hi2 e]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun e _ => ?_)
  · rw [integral_threshold (hp i)]
    linarith
  · rw [(integral_threshold_pair (hp (a e)) (hp (b e)) (c e)).2]
    have hmin : B e true true ≤ min (p (a e)) (p (b e)) :=
      le_min (by linarith [hrow e, hB e true false]) (by linarith [hcol e, hB e false true])
    have hΔ : c e true true - c e true false - c e false true + c e false false ≤ 0 := by
      linarith [hc e]
    have h10 : B e true false = p (a e) - B e true true := by linarith [hrow e]
    have h01 : B e false true = p (b e) - B e true true := by linarith [hcol e]
    have h00 : B e false false = 1 - p (a e) - p (b e) + B e true true := by
      linarith [hsum e]
    simp only [Fintype.sum_bool, h10, h01, h00]
    linarith [mul_le_mul_of_nonpos_right hmin hΔ]

/-! ### The Bethe variational problem at zero temperature -/

namespace SimpleGraph

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The energy of a configuration of a pairwise binary model; each edge is counted from its two
ends, whence the factor `1/2`. -/
noncomputable def pairEnergy (h : V → Bool → ℝ) (J : V → V → Bool → Bool → ℝ) (x : V → Bool) : ℝ :=
  ∑ i, h i (x i) + (∑ i, ∑ k ∈ G.neighborFinset i, J i k (x i) (x k)) / 2

/-- The defining formula of `pairEnergy`, for rewriting. -/
theorem pairEnergy_def (h : V → Bool → ℝ) (J : V → V → Bool → Bool → ℝ) (x : V → Bool) :
    G.pairEnergy h J x =
      ∑ i, h i (x i) + (∑ i, ∑ k ∈ G.neighborFinset i, J i k (x i) (x k)) / 2 := (rfl)

/-- The values of the Bethe functional of the model at inverse temperature `β` over the locally
consistent beliefs. -/
def betheValues (h : V → Bool → ℝ) (J : V → V → Bool → Bool → ℝ) (β : ℝ) : Set ℝ :=
  {y | ∃ (μ : V → Bool → ℝ) (p : V → V → Bool → Bool → ℝ),
    (∀ i s, 0 ≤ μ i s) ∧ (∀ i, ∑ s, μ i s = 1) ∧ (∀ i k s t, 0 ≤ p i k s t) ∧
    (∀ i k s t, p i k s t = p k i t s) ∧ (∀ i k, G.Adj i k → ∀ s, ∑ t, p i k s t = μ i s) ∧
    y = G.betheFunctional (fun i s => exp (-(β * h i s))) (fun i k s t => exp (-(β * J i k s t)))
      μ p}

/-- The defining formula of `betheValues`, for rewriting. -/
theorem mem_betheValues (h : V → Bool → ℝ) (J : V → V → Bool → Bool → ℝ) (β y : ℝ) :
    y ∈ G.betheValues h J β ↔ ∃ (μ : V → Bool → ℝ) (p : V → V → Bool → Bool → ℝ),
      (∀ i s, 0 ≤ μ i s) ∧ (∀ i, ∑ s, μ i s = 1) ∧ (∀ i k s t, 0 ≤ p i k s t) ∧
      (∀ i k s t, p i k s t = p k i t s) ∧ (∀ i k, G.Adj i k → ∀ s, ∑ t, p i k s t = μ i s) ∧
      y = G.betheFunctional (fun i s => exp (-(β * h i s)))
        (fun i k s t => exp (-(β * J i k s t))) μ p := Iff.rfl

/-- The entropy part of the Bethe functional. -/
private noncomputable def betheEntropy (μ : V → Bool → ℝ) (p : V → V → Bool → Bool → ℝ) : ℝ :=
  ∑ i, ∑ s, μ i s * ((G.degree i - 1) * log (μ i s)) -
    (∑ i, ∑ k ∈ G.neighborFinset i, ∑ s, ∑ t, p i k s t * log (p i k s t)) / 2

/-- The Bethe functional is `-β` times the expected energy plus the entropy. -/
private lemma betheFunctional_exp (h : V → Bool → ℝ) (J : V → V → Bool → Bool → ℝ) (β : ℝ)
    (μ : V → Bool → ℝ) (p : V → V → Bool → Bool → ℝ) :
    G.betheFunctional (fun i s => exp (-(β * h i s))) (fun i k s t => exp (-(β * J i k s t))) μ p =
      -(β * (∑ i, ∑ s, μ i s * h i s +
        (∑ i, ∑ k ∈ G.neighborFinset i, ∑ s, ∑ t, p i k s t * J i k s t) / 2)) +
      G.betheEntropy μ p := by
  have h1 (i : V) (s : Bool) : μ i s * (log (exp (-(β * h i s))) + (G.degree i - 1) * log (μ i s))
      = -(β * (μ i s * h i s)) + μ i s * ((G.degree i - 1) * log (μ i s)) := by
    rw [log_exp]; ring
  have h2 (i k : V) (s t : Bool) :
      p i k s t * (log (exp (-(β * J i k s t))) - log (p i k s t)) =
        -(β * (p i k s t * J i k s t)) - p i k s t * log (p i k s t) := by
    rw [log_exp]; ring
  simp only [betheFunctional_def, betheEntropy, h1, h2, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- A constant bounding the entropy part of the Bethe functional. -/
noncomputable def betheEntropyBound : ℝ :=
  ∑ i, |(G.degree i : ℝ) - 1| * 2 + (∑ i, (G.degree i : ℝ) * 4) / 2

/-- The defining formula of `betheEntropyBound`, for rewriting. -/
theorem betheEntropyBound_def :
    G.betheEntropyBound =
      ∑ i, |(G.degree i : ℝ) - 1| * 2 + (∑ i, (G.degree i : ℝ) * 4) / 2 := (rfl)

private lemma abs_mul_log_le_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |x * log x| ≤ 1 := by
  rcases h0.eq_or_lt with rfl | h0
  · simp
  · rw [mul_comm]
    exact (abs_log_mul_self_lt x h0 h1).le

private lemma betheEntropy_le {μ : V → Bool → ℝ} {p : V → V → Bool → Bool → ℝ}
    (hμ : ∀ i s, μ i s ∈ Icc (0 : ℝ) 1)
    (hp : ∀ i k, G.Adj i k → ∀ s t, p i k s t ∈ Icc (0 : ℝ) 1) :
    G.betheEntropy μ p ≤ G.betheEntropyBound := by
  rw [betheEntropyBound_def, betheEntropy, sub_eq_add_neg, ← neg_div]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (div_le_div_of_nonneg_right
    ((Finset.sum_neg_distrib ..).symm.trans_le (Finset.sum_le_sum fun i _ => ?_)) zero_le_two)
  · refine (Finset.sum_le_card_nsmul _ _ |(G.degree i : ℝ) - 1| fun s _ => ?_).trans_eq
      (by simp [mul_comm])
    rw [mul_left_comm]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_mul_log_le_one (hμ i s).1 (hμ i s).2)
  · rw [← G.card_neighborFinset_eq_degree, ← nsmul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_
    have hik : G.Adj i k := (G.mem_neighborFinset i k).1 hk
    have h (s t : Bool) : -(p i k s t * log (p i k s t)) ≤ 1 :=
      (neg_le_abs _).trans (abs_mul_log_le_one (hp i k hik s t).1 (hp i k hik s t).2)
    simp only [Fintype.sum_bool]
    linarith [h true true, h true false, h false true, h false false]

/-- A configuration, seen as deterministic beliefs, gives a value of the Bethe functional equal to
`-β` times its energy. -/
private lemma neg_mul_pairEnergy_mem_betheValues (h : V → Bool → ℝ)
    (J : V → V → Bool → Bool → ℝ) (β : ℝ) (x : V → Bool) :
    -(β * G.pairEnergy h J x) ∈ G.betheValues h J β := by
  set μ : V → Bool → ℝ := fun i s => if x i = s then 1 else 0 with hμ
  refine ⟨μ, fun i k s t => μ i s * μ k t, fun i s => by positivity, fun i => by simp [hμ],
    fun i k s t => by positivity, fun i k s t => mul_comm _ _,
    fun i k _ s => by simp [hμ], ?_⟩
  have h01 (i : V) (s : Bool) : log (μ i s) = 0 := by
    simp only [hμ]; split_ifs <;> simp
  have h02 (i k : V) (s t : Bool) : log (μ i s * μ k t) = 0 := by
    simp only [hμ]; split_ifs <;> simp
  rw [betheFunctional_exp]
  simp only [betheEntropy, h01, h02, mul_zero, Finset.sum_const_zero, zero_div, sub_zero,
    add_zero, pairEnergy_def]
  simp [hμ, ite_mul, mul_ite]

/-- **The local linear programming relaxation is tight:** no locally consistent beliefs have a
smaller expected energy than a ground state. -/
theorem pairEnergy_le_of_locallyConsistent (h : V → Bool → ℝ) (J : V → V → Bool → Bool → ℝ)
    (hJ : ∀ i k, G.Adj i k →
      J i k false false + J i k true true ≤ J i k false true + J i k true false)
    {x₀ : V → Bool} (hx₀ : ∀ x, G.pairEnergy h J x₀ ≤ G.pairEnergy h J x)
    {μ : V → Bool → ℝ} {p : V → V → Bool → Bool → ℝ} (hμ0 : ∀ i s, 0 ≤ μ i s)
    (hμ1 : ∀ i, ∑ s, μ i s = 1) (hp0 : ∀ i k s t, 0 ≤ p i k s t)
    (hps : ∀ i k s t, p i k s t = p k i t s)
    (hrow : ∀ i k, G.Adj i k → ∀ s, ∑ t, p i k s t = μ i s) :
    G.pairEnergy h J x₀ ≤ ∑ i, ∑ s, μ i s * h i s +
      (∑ i, ∑ k ∈ G.neighborFinset i, ∑ s, ∑ t, p i k s t * J i k s t) / 2 := by
  have hμf (i : V) : μ i false = 1 - μ i true := by
    have := hμ1 i
    rw [Fintype.sum_bool] at this
    linarith
  have hr (d : G.Dart) (s : Bool) : p d.fst d.snd s true + p d.fst d.snd s false = μ d.fst s := by
    simpa only [Fintype.sum_bool] using hrow _ _ d.adj s
  have hcl (d : G.Dart) : p d.fst d.snd true true + p d.fst d.snd false true = μ d.snd true := by
    have := hrow _ _ d.adj.symm true
    rw [Fintype.sum_bool] at this
    rwa [hps d.fst d.snd true true, hps d.fst d.snd false true]
  obtain ⟨x, hx⟩ := exists_energy_le_localCost (fun d : G.Dart => d.fst) (fun d => d.snd) h
    (fun d s t => J d.fst d.snd s t / 2) (fun d => by linarith [hJ _ _ d.adj])
    (p := fun i => μ i true) (fun i => ⟨hμ0 i true, by linarith [hμ0 i false, hμf i]⟩)
    (B := fun d => p d.fst d.snd) (fun d => hp0 _ _) (fun d => hr d true) hcl
    (fun d => by linarith [hr d true, hr d false, hμf d.fst])
  have hdart (F : V → V → ℝ) :
      ∑ d : G.Dart, F d.fst d.snd = ∑ i, ∑ k ∈ G.neighborFinset i, F i k := by
    rw [Finset.sum_sigma']
    exact Finset.sum_bij' (fun d _ => ⟨d.fst, d.snd⟩)
      (fun x hx => ⟨(x.1, x.2), (G.mem_neighborFinset _ _).1 (Finset.mem_sigma.1 hx).2⟩)
      (fun d _ => by simp [d.adj]) (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl)
  refine (hx₀ x).trans ?_
  rw [G.pairEnergy_def, Finset.sum_div]
  simp only [mul_div_assoc', ← Finset.sum_div, ← hμf] at hx
  rw [hdart fun i k => J i k (x i) (x k),
    hdart fun i k => ∑ s, ∑ t, p i k s t * J i k s t] at hx
  simpa only [Fintype.sum_bool, Finset.sum_div] using hx

/-- **The Bethe variational problem of an attractive binary model** on any graph: if `x₀` is a
ground state and `β ≥ 0`, the supremum of the Bethe functional over locally consistent beliefs
lies between `-β E(x₀)` and `-β E(x₀) + C`, `C` depending only on the graph. -/
theorem sSup_betheValues_mem_Icc (h : V → Bool → ℝ) (J : V → V → Bool → Bool → ℝ)
    (hJ : ∀ i k, G.Adj i k →
      J i k false false + J i k true true ≤ J i k false true + J i k true false)
    {x₀ : V → Bool} (hx₀ : ∀ x, G.pairEnergy h J x₀ ≤ G.pairEnergy h J x) {β : ℝ} (hβ : 0 ≤ β) :
    sSup (G.betheValues h J β) ∈
      Icc (-(β * G.pairEnergy h J x₀)) (-(β * G.pairEnergy h J x₀) + G.betheEntropyBound) := by
  have hub : ∀ y ∈ G.betheValues h J β,
      y ≤ -(β * G.pairEnergy h J x₀) + G.betheEntropyBound := by
    rintro y ⟨μ, p, hμ0, hμ1, hp0, hps, hrow, rfl⟩
    have hμI (i : V) (s : Bool) : μ i s ∈ Icc (0 : ℝ) 1 :=
      ⟨hμ0 i s, hμ1 i ▸ Finset.single_le_sum (fun t _ => hμ0 i t) (Finset.mem_univ s)⟩
    have hpI (i k : V) (hik : G.Adj i k) (s t : Bool) : p i k s t ∈ Icc (0 : ℝ) 1 :=
      ⟨hp0 i k s t, (Finset.single_le_sum (fun t' _ => hp0 i k s t') (Finset.mem_univ t)).trans
        ((hrow i k hik s).le.trans (hμI i s).2)⟩
    rw [betheFunctional_exp]
    refine add_le_add (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hβ))
      (G.betheEntropy_le hμI hpI)
    exact G.pairEnergy_le_of_locallyConsistent h J hJ hx₀ hμ0 hμ1 hp0 hps hrow
  have hmem := G.neg_mul_pairEnergy_mem_betheValues h J β x₀
  exact ⟨le_csSup ⟨_, hub⟩ hmem, csSup_le ⟨_, hmem⟩ hub⟩

/-- **Belief propagation finds the ground state at zero temperature** (Section 4.2): for an
attractive binary model on any graph, `sup Φ_Bethe / β → -min E`. -/
theorem tendsto_sSup_betheValues_div (h : V → Bool → ℝ) (J : V → V → Bool → Bool → ℝ)
    (hJ : ∀ i k, G.Adj i k →
      J i k false false + J i k true true ≤ J i k false true + J i k true false)
    {x₀ : V → Bool} (hx₀ : ∀ x, G.pairEnergy h J x₀ ≤ G.pairEnergy h J x) :
    Tendsto (fun β => sSup (G.betheValues h J β) / β) atTop (𝓝 (-G.pairEnergy h J x₀)) := by
  have hlim : Tendsto (fun β : ℝ => -G.pairEnergy h J x₀ + G.betheEntropyBound / β) atTop
      (𝓝 (-G.pairEnergy h J x₀)) := by
    simpa using (tendsto_const_nhds (x := G.betheEntropyBound)).div_atTop tendsto_id
      |>.const_add (-G.pairEnergy h J x₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_ <;>
  · filter_upwards [eventually_gt_atTop 0] with β hβ
    have hm := G.sSup_betheValues_mem_Icc h J hJ hx₀ hβ.le
    first
    | rw [le_div_iff₀ hβ]; linarith [hm.1]
    | rw [div_le_iff₀ hβ, add_mul, div_mul_cancel₀ _ hβ.ne']; linarith [hm.2]

end SimpleGraph
