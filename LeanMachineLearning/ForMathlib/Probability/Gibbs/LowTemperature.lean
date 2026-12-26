/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Distributions.Gibbs.LowTemperature

/-!
# Low-temperature finite Gibbs measures (in Tau Ceti)

This module contains no declarations. The results are Tau Ceti's: for an energy `U` on a finite
set, `TauCeti.gibbs U β` is `Measure.count.tilted fun x => -(β * U x)`
(`TauCeti.gibbs_eq_tilted`), and as `β → ∞` its point masses tend to the uniform law on the
minimizers of `U` (`TauCeti.tendsto_gibbs_real_singleton`,
`TauCeti.tendsto_tvDist_gibbs_uniformOn`) and its mean energy to the least energy
(`TauCeti.tendsto_sum_gibbs_real_singleton_mul`). For weights proportional to `exp (β * H x)`,
apply them to the energy `-H`.

## References

* D. Mitra, F. Romeo and A. Sangiovanni-Vincentelli, *Convergence and finite-time behavior of
  simulated annealing*, Advances in Applied Probability 18 (1986), 747-771.
-/
