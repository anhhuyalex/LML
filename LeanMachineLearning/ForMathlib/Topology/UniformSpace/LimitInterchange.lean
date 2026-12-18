/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Interchange of limits for a uniformly approximated family

If `F i x` is within `ε i → 0` of `A x` for all `x`, and each `F i` converges (along `l`) to `L i`,
then in a complete space `L i` converges (along `p`) to some `ℓ`, and `A x` converges (along `l`) to
the same `ℓ`.  Unlike `TendstoUniformly.tendsto_of_eventually_tendsto`, the limit `ℓ` of `L` is not
assumed: it is produced, since `A` is Cauchy along `l`. The general statement, in a complete uniform
space, is `exists_tendsto_of_tendstoUniformlyOnFilter`.

In `SpinGlasses/Panchenko/Foundations/ThermodynamicLimit.lean`, `i` is the inverse temperature
`β → ∞`, `x` the system size `N → ∞`, `F β N = F_N(β) / β` the normalized free energy,
`A N` the normalized ground-state energy and `ε β = log 2 / β`.
-/

@[expose] public section

open Filter Topology

/-- **Interchange of two limits** (Moore–Osgood) in a complete uniform space. If `F i → A` along
`p`, uniformly along `l`, and `F i` tends to `L i` along `l` for `p`-almost every `i`, then `A` and
`L` converge to the same limit. The existence of the limit is part of the conclusion. -/
theorem exists_tendsto_of_tendstoUniformlyOnFilter {ι α E : Type*} [UniformSpace E]
    [CompleteSpace E]
    {p : Filter ι} [p.NeBot] {l : Filter α} [l.NeBot] {F : ι → α → E} {L : ι → E} {A : α → E}
    (hF : TendstoUniformlyOnFilter F A p l) (hL : ∀ᶠ i in p, Tendsto (F i) l (𝓝 (L i))) :
    ∃ ℓ, Tendsto A l (𝓝 ℓ) ∧ Tendsto L p (𝓝 ℓ) := by
  have hA : Cauchy (l.map A) := by
    refine ⟨inferInstance, fun V hV => ?_⟩
    obtain ⟨W, hW, hWs, hWV⟩ := comp_comp_symm_mem_uniformity_sets hV
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (hF W hW)
    obtain ⟨i, hi, hLi⟩ := (hpa.and hL).exists
    have hC := hLi.cauchy_map.2 hW
    rw [prod_map_map_eq] at hC ⊢
    have h2 := hpb.prod_mk hpb
    rw [Filter.mem_map] at hC ⊢
    filter_upwards [hC, h2] with z h1 h2
    exact hWV ⟨F i z.2, ⟨F i z.1, hab hi h2.1, h1⟩, hWs.symm _ _ (hab hi h2.2)⟩
  obtain ⟨ℓ, hℓ⟩ := CompleteSpace.complete hA
  refine ⟨ℓ, hℓ, ?_⟩
  rw [Uniform.tendsto_nhds_right, tendsto_def]
  intro V hV
  obtain ⟨W, hW, hWs, hWV⟩ := comp_comp_symm_mem_uniformity_sets hV
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (hF W hW)
  filter_upwards [hpa, hL] with i hi hLi
  have h1 := (Uniform.tendsto_nhds_right.1 hLi) hW
  have h2 := (Uniform.tendsto_nhds_right.1 (show Tendsto A l (𝓝 ℓ) from hℓ)) hW
  have h1' : ∀ᶠ x in l, (L i, F i x) ∈ W := h1
  have h2' : ∀ᶠ x in l, (ℓ, A x) ∈ W := h2
  obtain ⟨x, hx1, hx2, hx3⟩ := (h1'.and (h2'.and hpb)).exists
  exact hWV ⟨F i x, ⟨A x, hx2, hab hi hx3⟩, hWs.symm _ _ hx1⟩

/-- **Interchange of limits for a uniformly approximated family** in a complete space, with an
explicit error bound. -/
theorem exists_tendsto_of_dist_le_of_tendsto {ι α E : Type*} [PseudoMetricSpace E] [CompleteSpace E]
    {p : Filter ι} [p.NeBot] {l : Filter α} [l.NeBot] {F : ι → α → E} {L : ι → E} {A : α → E}
    {ε : ι → ℝ} (hε : Tendsto ε p (𝓝 0)) (hF : ∀ᶠ i in p, ∀ x, dist (F i x) (A x) ≤ ε i)
    (hL : ∀ᶠ i in p, Tendsto (F i) l (𝓝 (L i))) :
    ∃ ℓ, Tendsto A l (𝓝 ℓ) ∧ Tendsto L p (𝓝 ℓ) := by
  refine exists_tendsto_of_tendstoUniformlyOnFilter
    (TendstoUniformly.tendstoUniformlyOnFilter (Metric.tendstoUniformly_iff.2 fun δ hδ => ?_)
      |>.mono_right le_top) hL
  filter_upwards [hF, hε.eventually (gt_mem_nhds hδ)] with i hi hεi x
  rw [dist_comm]; exact (hi x).trans_lt hεi

/-- **Interchange of limits when the limit of the approximating family is known** (the
three-epsilon argument). If for every large `i` the quantity `a i x` is asymptotically (along `l`)
equal to `b i`, `a i x` is close to `a₀ x` for all large `x` when `i` is close to `p`, and
`b i → b₀`, then `a₀ x` is asymptotically equal to `b₀`. In Talagrand's Lemma 6.7.11, `i = δ → 0`,
`x = N → ∞`. -/
theorem tendsto_dist_of_tendsto_dist_of_forall_dist_le {ι α E : Type*} [PseudoMetricSpace E]
    {p : Filter ι} [p.NeBot] {l : Filter α} {a : ι → α → E} {a₀ : α → E} {b : ι → E} {b₀ : E}
    (h₁ : ∀ᶠ i in p, Tendsto (fun x => dist (a i x) (b i)) l (𝓝 0))
    (h₂ : ∀ ε > 0, ∀ᶠ i in p, ∀ᶠ x in l, dist (a i x) (a₀ x) ≤ ε) (h₃ : Tendsto b p (𝓝 b₀)) :
    Tendsto (fun x => dist (a₀ x) b₀) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨i, hi₁, hi₂, hi₃⟩ := (h₁.and ((h₂ _ hε3).and (Metric.tendsto_nhds.1 h₃ _ hε3))).exists
  filter_upwards [Metric.tendsto_nhds.1 hi₁ _ hε3, hi₂] with x hx hx₂
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg] at hx ⊢
  calc dist (a₀ x) b₀ ≤ dist (a₀ x) (a i x) + dist (a i x) (b i) + dist (b i) b₀ :=
        (dist_triangle4 _ _ _ _)
    _ < ε := by
      rw [dist_comm (a₀ x)]
      linarith

end
