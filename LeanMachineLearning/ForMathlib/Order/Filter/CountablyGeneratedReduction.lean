/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Order.Filter.CountablyGenerated
public import Mathlib.Order.Filter.Tendsto

/-!
# Reduction of a limit to countably generated filters

Theorems such as dominated convergence need a countably generated filter. If the only hypothesis on
the filter is that some map `u` tends to a countably generated filter, then this restriction can be
removed: it suffices to treat the largest such filter, the preimage under `u`.

## Main results

* `Filter.Tendsto.of_forall_isCountablyGenerated`.
-/

public section

namespace Filter

/-- Let `u` tend to a countably generated filter `L` along `l`. If `f` tends to `L'` along every
countably generated filter along which `u` tends to `L`, then `f` tends to `L'` along `l`. -/
theorem Tendsto.of_forall_isCountablyGenerated {α β γ : Type*} {l : Filter α} {L : Filter β}
    {L' : Filter γ} [L.IsCountablyGenerated] {u : α → β} {f : α → γ} (hu : Tendsto u l L)
    (hf : ∀ l' : Filter α, l'.IsCountablyGenerated → Tendsto u l' L → Tendsto f l' L') :
    Tendsto f l L' :=
  (hf (comap u L) inferInstance tendsto_comap).mono_left hu.le_comap

end Filter
