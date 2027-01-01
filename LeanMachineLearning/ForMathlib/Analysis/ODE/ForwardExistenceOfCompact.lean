/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import TauCeti.Analysis.ODE.Maximal

/-!
# Forward existence on an open domain from an a priori compact bound

A solution of `w' = F w` for a field defined on an open set `D` exists for all forward times as soon
as solutions from the given starting point cannot leave a fixed compact subset of `D`. Such a bound
usually comes from a Lyapunov function with compact sublevel sets.

## Main results

* `exists_forall_nonneg_hasDerivAt_of_forall_isCompact`: existence on `[0, ∞)` for a
  time-dependent field, with a compact set for each horizon.
* `exists_forall_nonneg_hasDerivAt_of_isCompact`: existence on `[0, ∞)` of a solution staying in the
  compact set.

`exists_forward_flow` treats fields which are Lipschitz on the balls of the whole space; here the
domain may be any open set. The maximal solution and its escape from compact sets are Tau Ceti's
`TauCeti.odeMaximalSolution`.
-/

public section

open Set Filter Topology TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Forward existence from a priori compact bounds, time-dependent field.** Let `F` be
continuous on `ℝ × D`, with `D` open, and locally Lipschitz in the second variable uniformly in the
first. Suppose that for every horizon `T` there is a compact `K ⊆ D` in which every solution of
`w' = F s w` on `[0, t]`, `t ≤ T`, which starts at `w₀` and stays in `D` ends. Then there is a
solution from `w₀` on `[0, ∞)`. -/
theorem exists_forall_nonneg_hasDerivAt_of_forall_isCompact {F : ℝ → E → E} {D : Set E}
    (hD : IsOpen D) (hFc : ContinuousOn (fun p : ℝ × E => F p.1 p.2) (univ ×ˢ D))
    (hFL : ∀ p ∈ (univ : Set ℝ) ×ˢ D, ∃ (C : NNReal) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith C (F r) {x | (r, x) ∈ s})
    {w₀ : E} (hw₀ : w₀ ∈ D)
    (hbound : ∀ T : ℝ, ∃ K : Set E, IsCompact K ∧ K ⊆ D ∧ ∀ (u : ℝ → E) (t : ℝ), 0 ≤ t → t ≤ T →
      u 0 = w₀ → (∀ s ∈ Icc 0 t, u s ∈ D ∧ HasDerivAt u (F s (u s)) s) → u t ∈ K) :
    ∃ w : ℝ → E, w 0 = w₀ ∧ ∀ t, 0 ≤ t → w t ∈ D ∧ HasDerivAt w (F t (w t)) t := by
  set V : ℝ × E → E := fun p => F p.1 p.2 with hV
  set U : Set (ℝ × E) := univ ×ˢ D with hU
  have hUo : IsOpen U := isOpen_univ.prod hD
  set u := odeMaximalSolution V U 0 w₀ with hu
  set J := odeMaximalInterval V U 0 w₀ with hJ
  have h0U : ((0 : ℝ), w₀) ∈ U := ⟨mem_univ _, hw₀⟩
  have h0J : (0 : ℝ) ∈ J := (self_mem_odeMaximalInterval_iff hUo hFc hFL).2 h0U
  have hu0 : u 0 = w₀ := odeMaximalSolution_self
  have hsol : ∀ t ∈ J, u t ∈ D ∧ HasDerivAt u (F t (u t)) t := fun t ht =>
    ⟨(prodMk_odeMaximalSolution_mem_of_mem_odeMaximalInterval ht).2,
      hasDerivAt_odeMaximalSolution hFL ht⟩
  have hall : ∀ b, 0 ≤ b → b ∈ J := fun b hb => by
    obtain ⟨K, hK, hKD, hstay⟩ := hbound b
    refine mem_odeMaximalInterval_of_isCompact_of_mapsTo_Ico hFL hUo hFc h0U hb
      (isCompact_Icc.prod hK : IsCompact (Icc 0 b ×ˢ K)) (fun p hp => ⟨mem_univ _, hKD hp.2⟩)
      fun t ht => ⟨⟨ht.2.1, ht.2.2.le⟩, hstay u t ht.2.1 ht.2.2.le hu0 fun s hs =>
        hsol s (ordConnected_odeMaximalInterval.out h0J ht.1 hs)⟩
  exact ⟨u, hu0, fun t ht => hsol t (hall t ht)⟩

/-- **Forward existence from an a priori compact bound.** Let `F` be locally Lipschitz on an open
set `D` and `K ⊆ D` compact. Suppose that every solution of `w' = F w` on an interval `[0, t]` which
starts at `w₀` and stays in `D` ends in `K`. Then there is a solution from `w₀` on `[0, ∞)`, and it
stays in `K`. -/
theorem exists_forall_nonneg_hasDerivAt_of_isCompact {F : E → E} {D K : Set E} (hD : IsOpen D)
    (hF : LocallyLipschitzOn D F) (hK : IsCompact K) (hKD : K ⊆ D) {w₀ : E} (hw₀ : w₀ ∈ D)
    (hbound : ∀ (u : ℝ → E) (t : ℝ), 0 ≤ t → u 0 = w₀ →
      (∀ s ∈ Icc 0 t, u s ∈ D ∧ HasDerivAt u (F (u s)) s) → u t ∈ K) :
    ∃ w : ℝ → E, w 0 = w₀ ∧ ∀ t, 0 ≤ t → w t ∈ K ∧ HasDerivAt w (F (w t)) t := by
  have hFL : ∀ p ∈ (univ : Set ℝ) ×ˢ D, ∃ (C : NNReal) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r : ℝ, LipschitzOnWith C F {x | (r, x) ∈ s} := by
    intro p hp
    have hp2 := (mem_prod.1 hp).2
    obtain ⟨C, t, ht, hlip⟩ := hF hp2
    rw [hD.nhdsWithin_eq hp2] at ht
    exact ⟨C, univ ×ˢ t, prod_mem_nhds univ_mem ht, fun _ x hx y hy =>
      hlip (mem_prod.1 hx).2 (mem_prod.1 hy).2⟩
  obtain ⟨w, h0, hw⟩ := exists_forall_nonneg_hasDerivAt_of_forall_isCompact (F := fun _ => F) hD
    (hF.continuousOn.comp continuousOn_snd fun _ hp => (mem_prod.1 hp).2) hFL hw₀
    fun _ => ⟨K, hK, hKD, fun u t ht _ => hbound u t ht⟩
  exact ⟨w, h0, fun t ht => ⟨hbound w t ht h0 fun s hs => hw s hs.1, (hw t ht).2⟩⟩
