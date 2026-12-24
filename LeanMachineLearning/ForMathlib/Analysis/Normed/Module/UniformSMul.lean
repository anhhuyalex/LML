/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Uniform convergence of rescaled bounded functions

## Main results

* `tendstoUniformly_smul_of_norm_le`: if `r → ρ` and `F` is bounded then `r • F` tends to `ρ • F`
  uniformly. Mathlib's `TendstoLocallyUniformly.smul₀_of_isBoundedUnder` gives local uniformity
  only.
-/

public section

open Filter Topology

/-- Multiples of a bounded function by converging scalars converge uniformly. -/
theorem tendstoUniformly_smul_of_norm_le {α X 𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {l : Filter α} {r : α → 𝕜} {ρ : 𝕜}
    (hr : Tendsto r l (𝓝 ρ)) {F : X → E} {B : ℝ} (hF : ∀ x, ‖F x‖ ≤ B) :
    TendstoUniformly (fun n x => r n • F x) (fun x => ρ • F x) l := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  have h : Tendsto (fun n => ‖ρ - r n‖ * B) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := ρ)).sub hr).norm.mul_const B
  filter_upwards [h.eventually_lt_const hε] with n hn x
  rw [dist_eq_norm, ← sub_smul, norm_smul]
  exact (mul_le_mul_of_nonneg_left (hF x) (norm_nonneg _)).trans_lt hn
