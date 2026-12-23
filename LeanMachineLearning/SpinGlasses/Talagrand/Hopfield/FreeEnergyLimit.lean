/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.TendstoOfBoundaryAtTop
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.FreeEnergyLargeField
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricConvergence
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricFieldCurve

/-!
# The limit of the free energy of the Hopfield model at small load

For `β > 1`, `h ≥ 0`, the positive root `m` of `m = tanh (β m + h)` and a load
`α ≤ m⁴ / (L β)`, the mean free energy per site `N⁻¹ 𝔼 log Z` converges to the value found by Amit,
Gutfreund and Sompolinsky.

The proof integrates the derivative in the field, which is the magnetization `μ_N(h')`, over
`h' > h`. The magnetizations converge at every field `h' > h`, because the root increases with the
field and the load stays admissible. For large fields the free energy is
`h' + β (1 + α) / 2 + o(1)`, uniformly in `N`, so there is no loss of mass at infinity. The field
`h = 0` is included: no convergence of the overlaps is needed at the end point.

Talagrand's Theorem 10.8.1 in Volume II gives the rate `K / N` for `h > 0` in the larger region
(10.1). The theorem of this file gives only the limit. For the same limit see also E. Agliari,
A. Barra, P. Bianco, A. Fachechi and D. Pallara (Annales Henri Poincaré, 2026).

## Main results

* `SpinGlasses.eventually_abs_hopfield_freeEnergy_sub_le_atTop`: the behaviour at large fields.
* `SpinGlasses.exists_const_tendsto_hopfield_freeEnergy`: the limit of the free energy.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 10.8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

universe u v w

namespace SpinGlasses

/-- For `M / N → α` and `N → ∞`, the contribution of the exceptional event tends to zero. -/
private theorem tendsto_exceptional_bound {I : Type*} {l : Filter I} {M N : I → ℝ} {α : ℝ}
    (hN : Tendsto N l atTop) (hload : Tendsto (fun i => M i / N i) l (𝓝 α)) (β : ℝ) :
    Tendsto (fun i => (Real.log 2 + β * M i / 2) * (4 * Real.exp (-(6 * N i)))) l (𝓝 0) := by
  have h6 : Tendsto (fun i => 6 * N i) l atTop := hN.const_mul_atTop (by norm_num)
  have h1 : Tendsto (fun i => Real.exp (-(6 * N i))) l (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp h6
  have h2 : Tendsto (fun i => 6 * N i * Real.exp (-(6 * N i))) l (𝓝 0) := by
    simpa only [pow_one, Function.comp_def] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h6
  have h3 : Tendsto (fun i => 4 * Real.log 2 * Real.exp (-(6 * N i)) +
      β / 3 * (M i / N i * (6 * N i * Real.exp (-(6 * N i))))) l (𝓝 0) := by
    simpa using (h1.const_mul (4 * Real.log 2)).add ((hload.mul h2).const_mul (β / 3))
  refine h3.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with i hi
  field_simp
  ring

/-- **The free energy at large fields.** Consider systems with `N → ∞` and `M / N → α < 1`. Then
`p_N(h) = h + β (1 + α) / 2 + o(1)`: for every `ε > 0` and every large `h`, the error is at most `ε`
for all large `N`. -/
theorem eventually_abs_hopfield_freeEnergy_sub_le_atTop {I : Type*} {l : Filter I}
    {Ω : I → Type w} {ι : I → Type u} {κ : I → Type v} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] [∀ i, Fintype (κ i)] (k₀ : ∀ i, κ i)
    {ζ : ∀ i, ι i × κ i → Ω i → ℤˣ} (hpiv : ∀ i j ω, ζ i (j, k₀ i) ω = 1)
    (hind : ∀ i, iIndepFun (fun (q : {p : ι i × κ i // p.2 ≠ k₀ i}) => ζ i q.val) (P i))
    (hlaw : ∀ i, ∀ q : {p : ι i × κ i // p.2 ≠ k₀ i},
      HasLaw (ζ i q.val) (uniformOn (Set.univ : Set ℤˣ)) (P i))
    (hN : Tendsto (fun i => (Fintype.card (ι i) : ℝ)) l atTop) {α : ℝ} (hα : α < 1)
    (hload : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α))
    {β : ℝ} (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in atTop, ∀ᶠ i in l, |(Fintype.card (ι i) : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ : ι i → ℤˣ,
      Real.exp (-hopfieldHamiltonian β (fun _ => h) (fun j k => ζ i (j, k) ω) σ)) ∂P i -
        (h + β * (1 + α) / 2)| ≤ ε := by
  -- the parameter of the upper bound
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (β / 2 * (1 + α)) < ε / 2 := by
    refine ⟨ε / (4 * (|β / 2 * (1 + α)| + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [le_abs_self (β / 2 * (1 + α)), abs_nonneg (β / 2 * (1 + α))]
  have hexp : Tendsto (fun h : ℝ => Real.exp (-2 * (h - β * 1281 * (1 + δ⁻¹)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop_of_neg (by norm_num))
  have hshift : Tendsto (fun i => ((Fintype.card (κ i) : ℝ) - 1) / Fintype.card (ι i)) l (𝓝 α) := by
    simpa [sub_div] using hload.sub (tendsto_inv_atTop_zero.comp hN)
  have hbad := tendsto_exceptional_bound hN hload β
  filter_upwards [hexp.eventually (gt_mem_nhds (half_pos hε)), eventually_ge_atTop 0] with h hh hh0
  have hlow : Tendsto (fun i => β / 2 *
      (1 + ((Fintype.card (κ i) : ℝ) - 1) / Fintype.card (ι i)) + h) l
      (𝓝 (β / 2 * (1 + α) + h)) := ((hshift.const_add 1).const_mul _).add_const _
  have hup := ((((hshift.const_add 1).const_mul (β / 2)).const_mul (1 + δ)).add_const h).add_const
    (Real.exp (-2 * (h - β * 1281 * (1 + δ⁻¹)))) |>.add hbad
  have hlt : (1 + δ) * (β / 2 * (1 + α)) + h + Real.exp (-2 * (h - β * 1281 * (1 + δ⁻¹))) + 0 <
      β / 2 * (1 + α) + h + ε := by linarith
  have hload1 : ∀ᶠ i in l, Fintype.card (κ i) ≤ Fintype.card (ι i) := by
    filter_upwards [hload.eventually (gt_mem_nhds hα), hN.eventually_gt_atTop 0] with i h1 h2
    exact_mod_cast ((div_lt_one h2).1 h1).le
  filter_upwards [hlow.eventually (lt_mem_nhds (sub_lt_self _ hε)),
    hup.eventually (gt_mem_nhds hlt), hload1,
    hN.eventually_gt_atTop 0] with i h1 h2 h3 h4
  have h4' : 0 < Fintype.card (ι i) := by exact_mod_cast h4
  have e1 := le_hopfield_freeEnergy (k₀ i) (hpiv i) (hind i) (hlaw i) h4' β h
  have e2 := hopfield_freeEnergy_le (k₀ i) (hpiv i) (hind i) (hlaw i) h4' h3 hβ hδ hh0
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The limit of the free energy of the Hopfield model.** There is a constant `L` such that the
following holds for `β > 1`, `h ≥ 0`, the positive root `m = tanh (β m + h)` and every load
`0 ≤ α ≤ m⁴ / (L β)`. Consider any family of systems with `N = card ι + 1 → ∞` and `M / N → α`, with
first pattern identically one and independent uniform signs as the other entries. Then the mean free
energy per site converges to the replica-symmetric value (10.174) at the solution `(μ, q, r)` of the
replica-symmetric equations. The case `h = 0` is included. -/
theorem exists_const_tendsto_hopfield_freeEnergy :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 ≤ h → 0 < m → Real.tanh (β * m + h) = m →
      ∀ {α : ℝ}, 0 ≤ α → α ≤ m ^ 4 / (L * β) → ∀ {μ q r : ℝ}, IsHopfieldRSSolution α β h m μ q r →
      ∀ {I : Type*} {l : Filter I} [l.IsCountablyGenerated] {Ω : I → Type w} {ι : I → Type u}
      {κ : I → Type v} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
      [∀ i, IsProbabilityMeasure (P i)] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
      [∀ i, Fintype (κ i)] (k₀ : ∀ i, κ i) {ζ : ∀ i, Option (ι i) × κ i → Ω i → ℤˣ},
      (∀ i j ω, ζ i (j, k₀ i) ω = 1) →
      (∀ i, iIndepFun (fun (q : {p : Option (ι i) × κ i // p.2 ≠ k₀ i}) => ζ i q.val) (P i)) →
      (∀ i, ∀ q : {p : Option (ι i) × κ i // p.2 ≠ k₀ i},
        HasLaw (ζ i q.val) (uniformOn (Set.univ : Set ℤˣ)) (P i)) →
      Tendsto (fun i => (Fintype.card (ι i) : ℝ) + 1) l atTop →
      Tendsto (fun i => (Fintype.card (κ i) : ℝ) / (Fintype.card (ι i) + 1)) l (𝓝 α) →
      Tendsto (fun i => ((Fintype.card (ι i) : ℝ) + 1)⁻¹ * ∫ ω, Real.log
        (∑ σ : Option (ι i) → ℤˣ, Real.exp
          (-hopfieldHamiltonian β (fun _ => h) (fun j k => ζ i (j, k) ω) σ)) ∂P i) l
        (𝓝 (hopfieldRSFreeEnergy α β h μ q r)) := by
  classical
  obtain ⟨L₁, hL₁, H₁⟩ := exists_const_tendsto_overlap_replicaSymmetric.{u, v, w}
  obtain ⟨L₂, hL₂, H₂⟩ := exists_const_hopfieldRS_field_curve
  refine ⟨L₁ + L₂, by linarith, fun {β h m} hβ hh hm hroot {α} hα hαle {μ q r} hS => ?_⟩
  intro I l _ Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hload
  have hβ0 : 0 < β := by linarith
  have hm1 : m ≤ 1 := hroot ▸ (Real.tanh_lt_one _).le
  obtain ⟨hα1, hadm⟩ :=
    hopfield_load_admissible_of_le_div hL₂ (by linarith : L₂ ≤ L₁ + L₂) hβ hm hm1 hαle
  obtain ⟨m', x, hm', hx, hcont, hder, hlim⟩ := H₂ hβ hh hm hroot hα hadm
  obtain ⟨rfl, rfl, rfl⟩ : μ = (x h).1 ∧ q = (x h).2.1 ∧ r = (x h).2.2 := by
    rw [← (hx h self_mem_Ici).2.2.2 (μ, q, r) (hm' ▸ hS)]
    exact ⟨rfl, rfl, rfl⟩
  have hαlt : α < 1 := by
    refine hαle.trans_lt ((div_lt_one (by positivity)).2 ((pow_le_one₀ hm.le hm1).trans_lt ?_))
    nlinarith
  have hcard (i : I) : (Fintype.card (Option (ι i)) : ℝ) = Fintype.card (ι i) + 1 := by simp
  refine tendsto_of_tendsto_hasDerivAt_of_eventually_atTop
    (F := fun i h => ((Fintype.card (ι i) : ℝ) + 1)⁻¹ * ∫ ω, Real.log
      (∑ σ : Option (ι i) → ℤˣ, Real.exp
        (-hopfieldHamiltonian β (fun _ => h) (fun j k => ζ i (j, k) ω) σ)) ∂P i)
    (F' := fun i h => ∫ ω, ∫ σ, hopfieldMagnetization (fun j k => ζ i (j, k) ω) σ (k₀ i)
      ∂(Measure.count.tilted fun σ : Option (ι i) → ℤˣ =>
        -hopfieldHamiltonian β (fun _ => h) (fun j k => ζ i (j, k) ω) σ) ∂P i)
    (f := fun h => hopfieldRSFreeEnergy α β h (x h).1 (x h).2.1 (x h).2.2)
    (C := 1) (Eventually.of_forall fun i t _ => ?_) hder hcont
    (Eventually.of_forall fun i t _ => ?_) (fun t ht => ?_) fun ε hε => ?_
  · simpa only [hcard] using hasDerivAt_hopfield_freeEnergy (k₀ i) (hpiv i)
      (fun q => (hlaw i q).aemeasurable) β t
  · refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun ω => ?_)).trans_eq (by simp)
    exact abs_integral_hopfieldMagnetization_le_one (k₀ i) (fun j k => ζ i (j, k) ω) _
      fun j => hpiv i j ω
  · obtain ⟨-, h2, h3, -⟩ := hx t (Ioi_subset_Ici_self ht)
    -- the root increases strictly, so the load is strictly inside the region at `t`
    have hlt : m < m' t := Real.root_lt_root_of_field_lt hh ht hroot
      (hm.trans_le (hx t (Ioi_subset_Ici_self ht)).1) h2
    refine (H₁ hβ (hh.trans_lt ht) (hm.trans hlt) h2 hα (hαle.trans_lt ?_) h3 k₀ hpiv hind hlaw hN
      hload).1
    gcongr
    linarith
  · have e1 := eventually_abs_hopfield_freeEnergy_sub_le_atTop k₀ hpiv hind hlaw
      (by simpa only [hcard] using hN) hαlt (by simpa only [hcard] using hload) hβ0.le
      (half_pos hε)
    have e2 := Metric.tendsto_nhds.1 hlim (ε / 2) (half_pos hε)
    filter_upwards [e1, e2] with t h1 h2
    filter_upwards [h1] with i h3
    rw [hcard, abs_le] at h3
    rw [Real.dist_eq, abs_lt] at h2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩

end SpinGlasses
