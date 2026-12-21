/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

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

`tendsto_binomial_real_singleton` is the Poisson limit theorem for these measures: if `n p n → r`,
then `Bin(n, p n)` gives each value `k` asymptotically the probability that `Po(r)` gives it.
Mathlib proves the same limit for the explicit formula of the probabilities.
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
    setBernoulli_eq_map, Measure.map_map (measurable_of_countable _) hset]
  rfl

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

/-- **Poisson limit theorem.** If `n p n → r`, the probability that `Bin(n, p n)` takes the value
`k` tends to the probability that `Po(r)` takes it. -/
theorem tendsto_binomial_real_singleton {r : ℝ≥0} {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 r)) (k : ℕ) :
    Tendsto (fun n => Bin(n, p n).real {k}) atTop (𝓝 (Po(r).real {k})) := by
  simp only [binomial_real_singleton, poissonMeasure_real_singleton]
  exact tendsto_choose_mul_pow_of_tendsto_mul_atTop k hp

end ProbabilityTheory
