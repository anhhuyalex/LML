/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# A measure on a half-line is determined by its tails

The mass of the measure near the left end of the half-line can be infinite. So the theorems of
Mathlib for finite or locally finite measures, such as `MeasureTheory.Measure.ext_of_Ici`, do not
apply. The main example is the intensity `ζ x ^ (-1 - ζ) dx` on `(0, ∞)`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- **A measure on `(a, ∞)` is determined by its tails.** If `μ` and `ν` do not charge `(-∞, a]` and
have the same finite mass on `(s, ∞)` for every `s > a`, they are equal. The mass of `(a, ∞)` can be
infinite. -/
theorem ext_of_Ioi_of_lt {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [LinearOrder α] [OrderTopology α] [SecondCountableTopology α] [DenselyOrdered α] [NoMaxOrder α]
    {μ ν : Measure α} {a : α} (hμ : μ (Iic a) = 0) (hν : ν (Iic a) = 0)
    (hfin : ∀ s, a < s → μ (Ioi s) ≠ ∞) (h : ∀ s, a < s → μ (Ioi s) = ν (Ioi s)) : μ = ν := by
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictAnti_tendsto a
  have hr : μ.restrict (Ioi a) = ν.restrict (Ioi a) := by
    have hU : ⋃ n, Ioi (u n) = Ioi a := by
      refine Subset.antisymm (iUnion_subset fun n => Ioi_subset_Ioi (hu n).le) fun x hx => ?_
      exact mem_iUnion.2 (hlim.eventually_lt_const hx).exists
    rw [← hU, restrict_iUnion_congr]
    intro n
    have : IsFiniteMeasure (μ.restrict (Ioi (u n))) := ⟨by simpa using (hfin _ (hu n)).lt_top⟩
    refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioi α))
      isPiSystem_Ioi ?_ (by simpa using h _ (hu n))
    rintro _ ⟨t, rfl⟩
    simpa only [restrict_apply measurableSet_Ioi, Ioi_inter_Ioi] using
      h _ ((hu n).trans_le le_sup_right)
  have hres {ρ : Measure α} (hρ : ρ (Iic a) = 0) : ρ.restrict (Ioi a) = ρ :=
    restrict_eq_self_of_ae_mem (mem_ae_iff.2 (by rwa [ofPred_mem_eq, compl_Ioi]))
  rw [← hres hμ, ← hres hν, hr]

end MeasureTheory.Measure
