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

* `exists_forall_nonneg_hasDerivAt_of_isCompact`: existence on `[0, ∞)` of a solution staying in the
  compact set.

`exists_forward_flow` treats fields which are Lipschitz on the balls of the whole space; here the
domain may be any open set. The maximal solution and its escape from compact sets are Tau Ceti's
`TauCeti.odeMaximalSolution`.
-/

public section

open Set Filter Topology TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Forward existence from an a priori compact bound.** Let `F` be locally Lipschitz on an open
set `D` and `K ⊆ D` compact. Suppose that every solution of `w' = F w` on an interval `[0, t]` which
starts at `w₀` and stays in `D` ends in `K`. Then there is a solution from `w₀` on `[0, ∞)`, and it
stays in `K`. -/
theorem exists_forall_nonneg_hasDerivAt_of_isCompact {F : E → E} {D K : Set E} (hD : IsOpen D)
    (hF : LocallyLipschitzOn D F) (hK : IsCompact K) (hKD : K ⊆ D) {w₀ : E} (hw₀ : w₀ ∈ D)
    (hbound : ∀ (u : ℝ → E) (t : ℝ), 0 ≤ t → u 0 = w₀ →
      (∀ s ∈ Icc 0 t, u s ∈ D ∧ HasDerivAt u (F (u s)) s) → u t ∈ K) :
    ∃ w : ℝ → E, w 0 = w₀ ∧ ∀ t, 0 ≤ t → w t ∈ K ∧ HasDerivAt w (F (w t)) t := by
  set V : ℝ × E → E := fun p => F p.2 with hV
  set U : Set (ℝ × E) := univ ×ˢ D with hU
  have hUo : IsOpen U := isOpen_univ.prod hD
  have hVc : ContinuousOn V U :=
    hF.continuousOn.comp continuousOn_snd fun _ hp => (mem_prod.1 hp).2
  have hVL : ∀ p ∈ U, ∃ (C : NNReal) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith C (fun x => V (r, x)) {x | (r, x) ∈ s} := by
    intro p hp
    have hp2 := (mem_prod.1 hp).2
    obtain ⟨C, t, ht, hlip⟩ := hF hp2
    rw [hD.nhdsWithin_eq hp2] at ht
    exact ⟨C, univ ×ˢ t, prod_mem_nhds univ_mem ht, fun r x hx y hy =>
      hlip (mem_prod.1 hx).2 (mem_prod.1 hy).2⟩
  set u := odeMaximalSolution V U 0 w₀ with hu
  set J := odeMaximalInterval V U 0 w₀ with hJ
  have h0U : ((0 : ℝ), w₀) ∈ U := ⟨mem_univ _, hw₀⟩
  have h0J : (0 : ℝ) ∈ J := (self_mem_odeMaximalInterval_iff hUo hVc hVL).2 h0U
  have hu0 : u 0 = w₀ := odeMaximalSolution_self
  have hsol : ∀ t ∈ J, u t ∈ D ∧ HasDerivAt u (F (u t)) t := fun t ht =>
    ⟨(prodMk_odeMaximalSolution_mem_of_mem_odeMaximalInterval ht).2,
      hasDerivAt_odeMaximalSolution hVL ht⟩
  have hstay : ∀ t ∈ J, 0 ≤ t → u t ∈ K := fun t ht ht0 =>
    hbound u t ht0 hu0 fun s hs => hsol s (ordConnected_odeMaximalInterval.out h0J ht hs)
  have hall : ∀ b, 0 ≤ b → b ∈ J := fun b hb =>
    mem_odeMaximalInterval_of_isCompact_of_mapsTo_Ico hVL hUo hVc h0U hb
      (isCompact_Icc.prod hK : IsCompact (Icc 0 b ×ˢ K)) (fun p hp => ⟨mem_univ _, hKD hp.2⟩)
      fun t ht => ⟨⟨ht.2.1, ht.2.2.le⟩, hstay t ht.1 ht.2.1⟩
  exact ⟨u, hu0, fun t ht => ⟨hstay t (hall t ht) ht, (hsol t (hall t ht)).2⟩⟩
