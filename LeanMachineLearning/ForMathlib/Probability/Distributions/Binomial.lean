/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Analysis.SpecialFunctions.Choose
public import TauCeti.Analysis.SpecialFunctions.Complex.Log.OneAddPow

/-!
# Binomial counts and their Poisson limit

The number of successes among finitely many independent trials with the same success probability
`p` has the binomial law `Bin(n, p)`, whatever the set indexing the trials:

* `map_ncard_setBernoulli_eq_binomial`: a random subset of a finite set `u` with law `setBer(u, p)`
  has `Bin(u.ncard, p)` elements;
* `map_ncard_infinitePi_bernoulli`: independent Bernoulli propositions indexed by a finite type `ι`
  have `Bin(Nat.card ι, p)` true values;
* `map_ncard_row_infinitePi_bernoulli`: for an array of them, the counts along the rows are
  independent binomial variables, so that the mean of a function of these counts is a series
  against the product of the binomial laws (`integral_ncard_row_infinitePi_bernoulli`).

`tendsto_binomial_real_singleton` is the Poisson limit theorem for these measures, along any filter:
if `N i → ∞` and `N i p i → r`, then `Bin(N i, p i)` gives each value `k` asymptotically the
probability that `Po(r)` gives it. `tendsto_choose_mul_pow_of_tendsto_natCast_mul` is the same limit
for the explicit formula of the probabilities, which Mathlib proves for `N i = i`.
-/

@[expose] public section

open MeasureTheory Filter unitInterval
open scoped Topology NNReal

namespace ProbabilityTheory

/-- **A Bernoulli random subset of a finite set has a binomial number of elements.** -/
theorem map_ncard_setBernoulli_eq_binomial {ι : Type*} [Countable ι] {u : Set ι} (hu : u.Finite)
    (p : I) : setBer(u, p).map Set.ncard = Bin(u.ncard, p) :=
  Measure.ext_of_singleton fun k => by
    rw [map_ncard_setBernoulli_singleton hu, binomial_singleton]

/-- **Counting successes.** The number of true values among independent Bernoulli propositions of
parameter `p`, indexed by a finite type `ι`, has law `Bin(Nat.card ι, p)`. -/
theorem map_ncard_infinitePi_bernoulli {ι : Type*} [Finite ι] (p : I) :
    (Measure.infinitePi fun _ : ι => Ber(True, False, p)).map (fun x => {i | x i}.ncard) =
      Bin(Nat.card ι, p) := by
  have hu : (fun _ : ι => Ber(True, False, p)) = fun i : ι => Ber(i ∈ Set.univ, False, p) := by
    simp
  have hset : Measurable fun x : ι → Prop => {i | x i} := MeasurableEquiv.setOfPred.measurable
  rw [hu, ← Set.ncard_univ, ← map_ncard_setBernoulli_eq_binomial Set.finite_univ,
    setBernoulli_eq_map]
  exact (Measure.map_map (g := (Set.ncard : Set ι → ℕ)) (measurable_of_countable _) hset).symm

/-- **Counting successes along the rows of an array.** For independent Bernoulli propositions
`X (a, b)` of parameter `p`, with finitely many columns `b`, the numbers of true values in the rows
`a` are independent, each of law `Bin(Nat.card β, p)`. There may be infinitely many rows. -/
theorem map_ncard_row_infinitePi_bernoulli {α β : Type*} [Finite β] (p : I) :
    (Measure.infinitePi fun _ : α × β => Ber(True, False, p)).map
        (fun X a => {b | X (a, b)}.ncard) =
      Measure.infinitePi fun _ : α => Bin(Nat.card β, p) := by
  have hrow : Measurable fun x : β → Prop => {b | x b}.ncard := measurable_of_countable _
  have hrows : Measurable fun (x : α → β → Prop) (a : α) => {b | x a b}.ncard :=
    Measurable.of_eval fun a => hrow.comp (measurable_pi_apply a)
  have hcurry : (Measure.infinitePi fun _ : α × β => Ber(True, False, p)).map
      (fun X a b => X (a, b)) =
      Measure.infinitePi fun _ : α => Measure.infinitePi fun _ : β => Ber(True, False, p) :=
    Measure.infinitePi_map_curry fun (_ : α) (_ : β) => Ber(True, False, p)
  have hfac : (fun (X : α × β → Prop) (a : α) => {b | X (a, b)}.ncard) =
      (fun x : α → β → Prop => fun a => {b | x a b}.ncard) ∘ fun X a b => X (a, b) := rfl
  rw [hfac, ← Measure.map_map hrows (by fun_prop), hcurry,
    Measure.infinitePi_map_pi _ fun _ => hrow]
  simp only [map_ncard_infinitePi_bernoulli]

/-- **The mean of a function of the row counts.** For independent Bernoulli propositions `X (a, b)`
of parameter `p`, the mean of `f` of the numbers of true values in the rows is the series of `f d`
against the product of the binomial laws `Bin(Nat.card β, p)`. -/
theorem integral_ncard_row_infinitePi_bernoulli {α β E : Type*} [Fintype α] [Finite β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (p : I) {f : (α → ℕ) → E}
    (hf : Integrable f (Measure.pi fun _ : α => Bin(Nat.card β, p))) :
    ∫ X, f (fun a => {b | X (a, b)}.ncard)
        ∂(Measure.infinitePi fun _ : α × β => Ber(True, False, p)) =
      ∑' d, (Measure.pi fun _ : α => Bin(Nat.card β, p)).real {d} • f d := by
  rw [← integral_map (measurable_of_countable _).aemeasurable
    (by rw [map_ncard_row_infinitePi_bernoulli, Measure.infinitePi_eq_pi]
        exact hf.aestronglyMeasurable),
    map_ncard_row_infinitePi_bernoulli, Measure.infinitePi_eq_pi, integral_countable hf]

/-- **Poisson limit of the binomial probabilities, along any filter**: if `N i → ∞` and
`N i p i → r`, then `C(N i, k) (p i) ^ k (1 - p i) ^ (N i - k) → e^{-r} r ^ k / k!`. Mathlib's
`tendsto_choose_mul_pow_of_tendsto_mul_atTop` is the case `N i = i`. -/
theorem tendsto_choose_mul_pow_of_tendsto_natCast_mul {α : Type*} {l : Filter α} {N : α → ℕ}
    {p : α → ℝ} {r : ℝ} (hN : Tendsto N l atTop) (hp : Tendsto (fun i => N i * p i) l (𝓝 r))
    (k : ℕ) :
    Tendsto (fun i => (N i).choose k * p i ^ k * (1 - p i) ^ (N i - k)) l
      (𝓝 (Real.exp (-r) * r ^ k / k.factorial)) := by
  have hNR : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hinv : Tendsto (fun i => (N i : ℝ)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hNR
  have hp0 : Tendsto p l (𝓝 0) := by
    refine (zero_mul r ▸ hinv.mul hp).congr' ?_
    filter_upwards [hNR.eventually_gt_atTop 0] with i hi
    exact inv_mul_cancel_left₀ hi.ne' _
  have hone : Tendsto (fun i => (N i : ℝ) / N i) l (𝓝 1) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [hNR.eventually_gt_atTop 0] with i hi
      exact (div_self hi.ne').symm
  have hchoose := TauCeti.tendsto_choose_div_pow_of_tendsto_div hone hinv k
  have hexp : Tendsto (fun i => (1 - p i) ^ N i) l (𝓝 (Real.exp (-r))) := by
    have hg : Tendsto (fun i => (N i : ℂ) * ((-p i : ℝ) : ℂ)) l (𝓝 ((-r : ℝ) : ℂ)) :=
      ((Complex.continuous_ofReal.tendsto _).comp hp.neg).congr fun i => by simp
    refine tendsto_ofReal_iff.1 ?_
    simpa [sub_eq_add_neg] using Complex.tendsto_one_add_pow_exp_of_tendsto_mul hN hg
  have hlow : Tendsto (fun i => (1 - p i) ^ k) l (𝓝 1) := by
    simpa using (hp0.const_sub 1).pow k
  have h := ((hchoose.mul (hp.pow k)).mul hexp).div hlow one_ne_zero
  have hlim : 1 ^ k / (k.factorial : ℝ) * r ^ k * Real.exp (-r) / 1 =
      Real.exp (-r) * r ^ k / k.factorial := by ring
  refine (hlim ▸ h).congr' ?_
  filter_upwards [hN.eventually_ge_atTop k, hNR.eventually_gt_atTop 0,
    hp0.eventually_lt_const one_pos] with i hik hi hpi
  have h1 : (1 - p i) ^ k ≠ 0 := pow_ne_zero _ (sub_pos.2 hpi).ne'
  have hpow : (1 - p i) ^ (N i - k) * (1 - p i) ^ k = (1 - p i) ^ N i := by
    rw [← pow_add, Nat.sub_add_cancel hik]
  rw [Pi.div_apply, div_eq_iff h1, mul_assoc _ ((1 - p i) ^ _), hpow]
  field_simp
  ring

/-- **Poisson limit theorem.** If `N i → ∞` and `N i p i → r` along a filter, the probability that
`Bin(N i, p i)` takes the value `k` tends to the probability that `Po(r)` takes it. -/
theorem tendsto_binomial_real_singleton {α : Type*} {l : Filter α} {N : α → ℕ} {r : ℝ≥0}
    {p : α → I} (hN : Tendsto N l atTop) (hp : Tendsto (fun i => (N i : ℝ) * p i) l (𝓝 r))
    (k : ℕ) : Tendsto (fun i => Bin(N i, p i).real {k}) l (𝓝 (Po(r).real {k})) := by
  simp only [binomial_real_singleton, poissonMeasure_real_singleton]
  exact tendsto_choose_mul_pow_of_tendsto_natCast_mul hN hp k

end ProbabilityTheory
