/-
Copyright (c) 2026 The Tau Ceti contributors and LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.Deriv
public import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.Basic
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Probability.Moments.Basic

/-! # Exponential-moment bounds and the Gärtner–Ellis theorem

We state the bounds as eventual exponential inequalities, as in `VaradhanLDP`. The
Legendre–Fenchel rate takes values in `EReal`, so a point can have infinite rate.
The compact upper bound adapts the finite-cover argument from TauCeti's
`Probability/LargeDeviations/ExponentialChebyshev.lean`.

See Dembo and Zeitouni, *Large Deviations Techniques and Applications*, Theorem 2.3.6.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

variable {ι X : Type*} {l : Filter ι} {a : ι → ℝ}
  [MeasurableSpace X] {μ : ι → Measure X}

private theorem eventually_measure_biUnion_finset_le_exp {J : Type*} {s : Finset J}
    {U : J → Set X} {c : J → ℝ} {b : ℝ} (ha : Tendsto a l atTop)
    (hc : ∀ j ∈ s, b < c j)
    (hU : ∀ j ∈ s, ∀ᶠ i in l, μ i (U j) ≤ ENNReal.ofReal (Real.exp (-(a i * c j)))) :
    ∀ᶠ i in l, μ i (⋃ j ∈ s, U j) ≤ ENNReal.ofReal (Real.exp (-(a i * b))) := by
  have hsum : Tendsto (fun i => ∑ j ∈ s, Real.exp (a i * (b - c j))) l (𝓝 0) := by
    simpa using tendsto_finsetSum s (fun j hj =>
      Real.tendsto_exp_atBot.comp (ha.atTop_mul_const_of_neg (sub_neg.2 (hc j hj))))
  filter_upwards [(Finset.eventually_all s).2 hU, hsum.eventually (gt_mem_nhds zero_lt_one)]
    with i hi hsmall
  calc
    μ i (⋃ j ∈ s, U j) ≤ ∑ j ∈ s, μ i (U j) := measure_biUnion_finset_le s U
    _ ≤ ∑ j ∈ s, ENNReal.ofReal (Real.exp (-(a i * c j))) := Finset.sum_le_sum hi
    _ = ENNReal.ofReal (Real.exp (-(a i * b)) * ∑ j ∈ s, Real.exp (a i * (b - c j))) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ =>
        mul_nonneg (Real.exp_pos _).le (Real.exp_pos (a i * (b - c j))).le)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Real.exp_add]
      congr 2
      ring
    _ ≤ ENNReal.ofReal (Real.exp (-(a i * b))) := by
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (Real.exp_pos _).le hsmall.le)

private theorem eventually_measure_le_exp_of_le_cgf (ha : Tendsto a l atTop)
    {f : X → ℝ} {r b : ℝ}
    (hint : ∀ᶠ i in l, Integrable (fun x => Real.exp (a i * f x)) (μ i))
    (hcgf : ∀ᶠ i in l, (a i)⁻¹ * cgf f (μ i) (a i) ≤ r)
    {S : Set X} (hS : S ⊆ {x | b + r ≤ f x}) :
    ∀ᶠ i in l, μ i S ≤ ENNReal.ofReal (Real.exp (-(a i * b))) := by
  filter_upwards [ha.eventually_gt_atTop 0, hint, hcgf] with i hi hint hr
  have hr' : cgf f (μ i) (a i) ≤ a i * r := by
    rwa [← div_eq_inv_mul, div_le_iff₀ hi, mul_comm] at hr
  let z := ENNReal.ofReal (Real.exp (a i * (b + r)))
  have hz₀ : z ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hz_top : z ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    μ i S ≤ μ i {x | z ≤ ENNReal.ofReal (Real.exp (a i * f x))} := by
      apply measure_mono
      intro x hx
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hS hx) hi.le))
    _ ≤ (∫⁻ x, ENNReal.ofReal (Real.exp (a i * f x)) ∂(μ i)) / z :=
      meas_ge_le_lintegral_div hint.aemeasurable.ennreal_ofReal hz₀ hz_top
    _ ≤ ENNReal.ofReal (Real.exp (a i * r)) / z := by
      gcongr
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hr'))
    _ = ENNReal.ofReal (Real.exp (-(a i * b))) := by
      dsimp [z]
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
      congr 2
      ring

/-- Compact-set upper bound from exponential tests. Each lower semicontinuous test may have a
different upper bound on its limiting scaled CGF. No differentiability or probability
normalization is required. The reference is the compact upper bound in
TauCeti's `Probability/LargeDeviations/ExponentialChebyshev.lean`. -/
theorem eventually_measure_isCompact_le_exp_of_cgf [TopologicalSpace X]
    {J : Type*} {f : J → X → ℝ} {Λ : J → ℝ}
    (ha : Tendsto a l atTop) (hf : ∀ j, LowerSemicontinuous (f j))
    (hint : ∀ j, ∀ᶠ i in l, Integrable (fun x => Real.exp (a i * f j x)) (μ i))
    (hcgf : ∀ j r, Λ j < r → ∀ᶠ i in l, (a i)⁻¹ * cgf (f j) (μ i) (a i) ≤ r)
    {K : Set X} (hK : IsCompact K) {b : ℝ}
    (hb : ∀ x ∈ K, ∃ j, b < f j x - Λ j) :
    ∀ᶠ i in l, μ i K ≤ ENNReal.ofReal (Real.exp (-(a i * b))) := by
  have hlocal : ∀ x ∈ K, ∃ (U : Set X) (c : ℝ), U ∈ 𝓝 x ∧ b < c ∧
      ∀ᶠ i in l, μ i U ≤ ENNReal.ofReal (Real.exp (-(a i * c))) := by
    intro x hx
    obtain ⟨j, hj⟩ := hb x hx
    obtain ⟨c, hbc, hc⟩ := exists_between hj
    obtain ⟨r, hr, hrx⟩ : ∃ r, Λ j < r ∧ r < f j x - c := exists_between (by linarith)
    refine ⟨{y | c + r < f j y}, c, (hf j).isOpen_preimage (c + r) |>.mem_nhds ?_, hbc, ?_⟩
    · change c + r < f j x
      linarith
    · exact eventually_measure_le_exp_of_le_cgf ha (hint j) (hcgf j r hr)
        (fun _ hy => (show c + r ≤ _ from le_of_lt hy))
  choose! U c hU hc hbound using hlocal
  obtain ⟨s, hs, hcover⟩ := hK.elim_nhds_subcover U hU
  exact (eventually_measure_biUnion_finset_le_exp ha (fun j hj => hc j (hs j hj))
    (fun j hj => hbound j (hs j hj))).mono fun i hi => (measure_mono hcover).trans hi

/-- Closed-set upper bound from exponential tests on an arbitrary topological measure space.
Exponential tightness supplies a compact set whose complement has arbitrarily small
exponential rate. In a finite-dimensional real space, linear coordinate tests provide
this tightness by bounding the complement of a compact box. -/
theorem eventually_measure_isClosed_le_exp_of_cgf_of_exponentiallyTight [TopologicalSpace X]
    {J : Type*} {f : J → X → ℝ} {Λ : J → ℝ}
    (ha : Tendsto a l atTop) (hf : ∀ j, LowerSemicontinuous (f j))
    (hint : ∀ j, ∀ᶠ i in l, Integrable (fun x => Real.exp (a i * f j x)) (μ i))
    (hcgf : ∀ j r, Λ j < r → ∀ᶠ i in l, (a i)⁻¹ * cgf (f j) (μ i) (a i) ≤ r)
    (htight : ∀ c : ℝ, ∃ K : Set X, IsCompact K ∧
      ∀ᶠ i in l, μ i Kᶜ ≤ ENNReal.ofReal (Real.exp (-(a i * c))))
    {F : Set X} (hF : IsClosed F) {b : ℝ}
    (hb : (b : EReal) < ⨅ x ∈ F, ⨆ j, ((f j x - Λ j : ℝ) : EReal)) :
    ∀ᶠ i in l, μ i F ≤ ENNReal.ofReal (Real.exp (-(a i * b))) := by
  obtain ⟨c, hbc, hc⟩ := EReal.exists_between_coe_real hb
  obtain ⟨K, hK, ht⟩ := htight c
  have hFK := eventually_measure_isCompact_le_exp_of_cgf ha hf hint hcgf
    (hK.inter_left hF) (b := c) (fun x hx => by
      obtain ⟨j, hj⟩ := lt_iSup_iff.1 (hc.trans_le (iInf₂_le x hx.1))
      exact ⟨j, EReal.coe_lt_coe_iff.1 hj⟩)
  let U (j : Bool) := if j then F ∩ K else Kᶜ
  have hU : ∀ j, ∀ᶠ i in l, μ i (U j) ≤ ENNReal.ofReal (Real.exp (-(a i * c))) := by
    intro j
    cases j
    · exact ht
    · exact hFK
  have hcover : F ⊆ ⋃ j ∈ (Finset.univ : Finset Bool), U j := by
    intro x hx
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    by_cases hk : x ∈ K
    · exact ⟨true, hx, hk⟩
    · exact ⟨false, hk⟩
  exact (eventually_measure_biUnion_finset_le_exp ha (fun _ _ => EReal.coe_lt_coe_iff.1 hbc)
    (fun j _ => hU j)).mono fun i hi => (measure_mono hcover).trans hi

/-- Finitely many exponential tests give exponential tightness when their common sublevel sets
are compact. The tests may depend on the ambient space, while the speed and measures are
arbitrary. -/
theorem exists_isCompact_eventually_measure_compl_le_exp_of_cgf [TopologicalSpace X]
    {J : Type*} [Finite J] {f : J → X → ℝ} {Λ : J → ℝ}
    (ha : Tendsto a l atTop)
    (hint : ∀ j, ∀ᶠ i in l, Integrable (fun x => Real.exp (a i * f j x)) (μ i))
    (hcgf : ∀ j r, Λ j < r → ∀ᶠ i in l, (a i)⁻¹ * cgf (f j) (μ i) (a i) ≤ r)
    (hcompact : ∀ r : J → ℝ, IsCompact {x | ∀ j, f j x ≤ r j}) (c : ℝ) :
    ∃ K : Set X, IsCompact K ∧ ∀ᶠ i in l, μ i Kᶜ ≤ ENNReal.ofReal (Real.exp (-(a i * c))) := by
  let _ := Fintype.ofFinite J
  let K := {x | ∀ j, f j x ≤ c + 1 + (Λ j + 1)}
  let U (j : J) := {x | c + 1 + (Λ j + 1) ≤ f j x}
  have hU (j : J) : ∀ᶠ i in l, μ i (U j) ≤ ENNReal.ofReal (Real.exp (-(a i * (c + 1)))) :=
    eventually_measure_le_exp_of_le_cgf ha (hint j) (hcgf j _ (lt_add_one (Λ j))) subset_rfl
  have hcover : Kᶜ ⊆ ⋃ j ∈ (Finset.univ : Finset J), U j := by
    intro x hx
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    simp only [K, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨j, hj⟩ := hx
    exact ⟨j, hj.le⟩
  refine ⟨K, hcompact _, ?_⟩
  exact (eventually_measure_biUnion_finset_le_exp ha (fun _ _ => lt_add_one c)
    (fun j _ => hU j)).mono fun i hi => (measure_mono hcover).trans hi

omit [MeasurableSpace X] in
private theorem exists_isCompact_common_sublevel_of_mem_nhds_zero
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {D : Set (X →L[ℝ] ℝ)} (hD : D ∈ 𝓝 0) :
    ∃ f : (Fin (Module.finrank ℝ X) × Bool) → (X →L[ℝ] ℝ),
      (∀ j, f j ∈ D) ∧ ∀ r : (Fin (Module.finrank ℝ X) × Bool) → ℝ,
        IsCompact {x | ∀ j, f j x ≤ r j} := by
  let J := Fin (Module.finrank ℝ X)
  let e := (Module.finBasis ℝ X).equivFunL
  let g (j : J) : X →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp e.toContinuousLinearMap
  let u (j : J × Bool) : X →L[ℝ] ℝ := if j.2 then g j.1 else -g j.1
  have hu (j : J × Bool) : ∃ s : ℝ, 0 < s ∧ s • u j ∈ D := by
    have hc : Continuous (fun s : ℝ => s • u j) := by fun_prop
    have he : ∀ᶠ s : ℝ in 𝓝 0, s • u j ∈ D :=
      hc.continuousAt.preimage_mem_nhds (by simpa using hD)
    have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := eventually_mem_nhdsWithin
    exact (hs.and (he.filter_mono nhdsWithin_le_nhds)).exists
  choose s hs hsu using hu
  refine ⟨fun j => s j • u j, hsu, fun r => ?_⟩
  let K : Set (J → ℝ) := Set.pi univ (fun j =>
    Icc (-(r (j, false) / s (j, false))) (r (j, true) / s (j, true)))
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have he : {x : X | ∀ j : J × Bool, (s j • u j) x ≤ r j} = e.symm '' K := by
    have htrue (x : X) (j : J) :
        (s (j, true) • u (j, true)) x ≤ r (j, true) ↔ e x j ≤ r (j, true) / s (j, true) := by
      change s (j, true) * e x j ≤ r (j, true) ↔ _
      rw [le_div_iff₀ (hs _), mul_comm]
    have hfalse (x : X) (j : J) :
        (s (j, false) • u (j, false)) x ≤ r (j, false) ↔
          -(r (j, false) / s (j, false)) ≤ e x j := by
      change s (j, false) * -(e x j) ≤ r (j, false) ↔ _
      rw [neg_le, le_div_iff₀ (hs _), mul_comm]
    ext x
    rw [ContinuousLinearEquiv.image_symm_eq_preimage]
    constructor
    · intro hx j _
      exact ⟨(hfalse x j).1 (hx (j, false)), (htrue x j).1 (hx (j, true))⟩
    · rintro hx ⟨j, v⟩
      have hj := hx j (mem_univ j)
      cases v
      · exact (hfalse x j).2 hj.1
      · exact (htrue x j).2 hj.2
  rw [he]
  exact hK.image e.symm.continuous

/-- The Gärtner–Ellis closed-set upper bound using slopes from a neighborhood of zero in
the continuous dual. The signed coordinates can be scaled to stay in that neighborhood. -/
theorem eventually_measure_isClosed_le_exp_of_tendsto_cgf_dual_of_mem_nhds_zero
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {D : Set (X →L[ℝ] ℝ)} (hD : D ∈ 𝓝 0) {Λ : (X →L[ℝ] ℝ) → ℝ}
    (ha : Tendsto a l atTop)
    (hint : ∀ f ∈ D, ∀ᶠ i in l, Integrable (fun x => Real.exp (a i * f x)) (μ i))
    (hΛ : ∀ f ∈ D, Tendsto (fun i => (a i)⁻¹ * cgf f (μ i) (a i)) l (𝓝 (Λ f)))
    {F : Set X} (hF : IsClosed F) {b : ℝ}
    (hb : (b : EReal) < ⨅ x ∈ F, ⨆ f : D, (((f : X →L[ℝ] ℝ) x - Λ f : ℝ) : EReal)) :
    ∀ᶠ i in l, μ i F ≤ ENNReal.ofReal (Real.exp (-(a i * b))) := by
  have hcgf (f : X →L[ℝ] ℝ) (hf : f ∈ D) (r : ℝ) (hr : Λ f < r) :
      ∀ᶠ i in l, (a i)⁻¹ * cgf f (μ i) (a i) ≤ r :=
    ((hΛ f hf).eventually (gt_mem_nhds hr)).mono fun _ hi => hi.le
  refine eventually_measure_isClosed_le_exp_of_cgf_of_exponentiallyTight ha
    (f := fun f : D => (f : X →L[ℝ] ℝ)) (fun f => f.val.continuous.lowerSemicontinuous)
    (fun f => hint f f.property) (fun f => hcgf f f.property) (fun c => ?_) hF hb
  obtain ⟨f, hf, hcompact⟩ := exists_isCompact_common_sublevel_of_mem_nhds_zero hD
  exact exists_isCompact_eventually_measure_compl_le_exp_of_cgf ha
    (fun j => hint (f j) (hf j)) (fun j => hcgf (f j) (hf j)) hcompact c

/-- The Gärtner–Ellis closed-set upper bound on a finite-dimensional real normed space.
Continuous linear functionals define the Legendre–Fenchel transform of the limiting CGF.
A finite family of signed coordinate functionals gives exponential tightness. -/
theorem eventually_measure_isClosed_le_exp_of_tendsto_cgf_dual
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {Λ : (X →L[ℝ] ℝ) → ℝ}
    (ha : Tendsto a l atTop)
    (hint : ∀ f : X →L[ℝ] ℝ, ∀ᶠ i in l,
      Integrable (fun x => Real.exp (a i * f x)) (μ i))
    (hΛ : ∀ f : X →L[ℝ] ℝ,
      Tendsto (fun i => (a i)⁻¹ * cgf f (μ i) (a i)) l (𝓝 (Λ f)))
    {F : Set X} (hF : IsClosed F) {b : ℝ}
    (hb : (b : EReal) < ⨅ x ∈ F, ⨆ f : X →L[ℝ] ℝ, ((f x - Λ f : ℝ) : EReal)) :
    ∀ᶠ i in l, μ i F ≤ ENNReal.ofReal (Real.exp (-(a i * b))) := by
  refine eventually_measure_isClosed_le_exp_of_tendsto_cgf_dual_of_mem_nhds_zero
    (D := univ) univ_mem ha (fun f _ => hint f) (fun f _ => hΛ f) hF ?_
  simpa only [iSup_subtype, mem_univ, iSup_pos] using hb

private theorem iSup_sub_eq_iSup_subtype_toReal {T : Type*}
    (f : T → ℝ) (L : T → EReal) (hbot : ∀ t, L t ≠ ⊥) :
    (⨆ t, (f t : EReal) - L t) = ⨆ t : {t | L t ≠ ⊤}, ((f t - (L t).toReal : ℝ) : EReal) := by
  have he (t : T) (ht : L t ≠ ⊤) : ((f t - (L t).toReal : ℝ) : EReal) = (f t : EReal) - L t := by
    rw [EReal.coe_sub, EReal.coe_toReal ht (hbot t)]
  refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun t => ?_)
  · by_cases ht : L t = ⊤
    · simp [ht, EReal.sub_top]
    · rw [← he t ht]
      exact le_iSup (fun t : {t | L t ≠ ⊤} => ((f t - (L t).toReal : ℝ) : EReal)) ⟨t, ht⟩
  · rw [he t t.property]
    exact le_iSup (fun t => (f t : EReal) - L t) t

/-- The Gärtner–Ellis closed-set upper bound for an extended-real limiting cumulant.
Convergence and integrability are used only on the effective domain, which contains
a neighborhood of zero. -/
theorem eventually_measure_isClosed_le_exp_of_tendsto_cgf_dual_toReal
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {L : (X →L[ℝ] ℝ) → EReal}
    (ha : Tendsto a l atTop) (hD : {t | L t ≠ ⊤} ∈ 𝓝 0) (hbot : ∀ t, L t ≠ ⊥)
    (hint : ∀ f, L f ≠ ⊤ → ∀ᶠ i in l, Integrable (fun x => Real.exp (a i * f x)) (μ i))
    (hΛ : ∀ f, L f ≠ ⊤ → Tendsto (fun i => (a i)⁻¹ * cgf f (μ i) (a i)) l (𝓝 (L f).toReal))
    {F : Set X} (hF : IsClosed F) {b : ℝ}
    (hb : (b : EReal) < ⨅ x ∈ F, ⨆ f : X →L[ℝ] ℝ, (f x : EReal) - L f) :
    ∀ᶠ i in l, μ i F ≤ ENNReal.ofReal (Real.exp (-(a i * b))) := by
  refine eventually_measure_isClosed_le_exp_of_tendsto_cgf_dual_of_mem_nhds_zero hD ha hint hΛ hF ?_
  simpa only [iSup_sub_eq_iSup_subtype_toReal _ L hbot] using hb

omit [MeasurableSpace X] in
/-- A supremum of continuous affine functions indexed by a neighborhood of zero in the dual
has compact real sublevel sets in finite dimension. -/
theorem isCompact_sublevel_iSup_apply_sub
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {D : Set (X →L[ℝ] ℝ)} (hD : D ∈ 𝓝 0) (Λ : (X →L[ℝ] ℝ) → ℝ) (c : ℝ) :
    IsCompact {x : X | (⨆ f : D, (((f : X →L[ℝ] ℝ) x - Λ f : ℝ) : EReal)) ≤ (c : EReal)} := by
  have hlsc : LowerSemicontinuous
      (fun x : X => ⨆ f : D, (((f : X →L[ℝ] ℝ) x - Λ f : ℝ) : EReal)) :=
    lowerSemicontinuous_iSup fun f =>
      (continuous_coe_real_ereal.comp (f.val.continuous.sub continuous_const)).lowerSemicontinuous
  obtain ⟨f, hf, hcompact⟩ := exists_isCompact_common_sublevel_of_mem_nhds_zero hD
  refine (hcompact (fun j => c + Λ (f j))).of_isClosed_subset (hlsc.isClosed_preimage _) ?_
  intro x hx j
  have h := EReal.coe_le_coe_iff.1 ((le_iSup (fun t : D =>
    (((t : X →L[ℝ] ℝ) x - Λ t : ℝ) : EReal)) ⟨f j, hf j⟩).trans hx)
  exact sub_le_iff_le_add.1 h

/-- The zero slope makes the conjugate nonnegative if its limiting scaled CGF comes
from probability measures. Only the moment at zero is used. -/
theorem iSup_apply_sub_nonneg_of_tendsto_cgf_dual_zero [NormedAddCommGroup X] [NormedSpace ℝ X]
    [l.NeBot] {L : (X →L[ℝ] ℝ) → EReal} (hprob : ∀ᶠ i in l, IsProbabilityMeasure (μ i))
    (hΛ : Tendsto (fun i => (((a i)⁻¹ * cgf (0 : X → ℝ) (μ i) (a i) : ℝ) : EReal))
      l (𝓝 (L 0))) (x : X) :
    0 ≤ ⨆ f : X →L[ℝ] ℝ, (f x : EReal) - L f := by
  have hconst : Tendsto (fun i => (((a i)⁻¹ * cgf (0 : X → ℝ) (μ i) (a i) : ℝ) : EReal))
      l (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hprob] with i hp
    have := hp
    simp [cgf_zero_fun]
  have hzero : L 0 = 0 := tendsto_nhds_unique hΛ hconst
  simpa only [hzero, zero_apply, EReal.coe_zero, sub_zero] using
    (le_iSup (fun f : X →L[ℝ] ℝ => (f x : EReal) - L f) 0)

omit [MeasurableSpace X] in
/-- Compact real sublevel sets of the conjugate of an extended-real function finite in a
neighborhood of zero. -/
theorem isCompact_sublevel_iSup_apply_sub_of_ne_bot
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {L : (X →L[ℝ] ℝ) → EReal}
    (hD : {t | L t ≠ ⊤} ∈ 𝓝 0) (hbot : ∀ t, L t ≠ ⊥) (c : ℝ) :
    IsCompact {x : X | (⨆ f : X →L[ℝ] ℝ, (f x : EReal) - L f) ≤ (c : EReal)} := by
  simp_rw [iSup_sub_eq_iSup_subtype_toReal _ L hbot]
  exact isCompact_sublevel_iSup_apply_sub hD (fun t => (L t).toReal) c

/-- An event with tilted mass eventually bounded away from zero has a lower bound under the
original measure. The loss is the upper bound on the tilt observable on the event minus its
limiting scaled CGF. No topology or differentiability is needed for this change of measure. -/
theorem eventually_exp_le_measure_of_tilted_ge (ha : Tendsto a l atTop)
    (hfin : ∀ᶠ i in l, IsFiniteMeasure (μ i)) {f : X → ℝ}
    (hint : ∀ᶠ i in l, Integrable (fun x => Real.exp (a i * f x)) (μ i))
    {Λ : ℝ} (hΛ : Tendsto (fun i => (a i)⁻¹ * cgf f (μ i) (a i)) l (𝓝 Λ))
    {S : Set X} (hS : MeasurableSet S) {A : ℝ} (hA : ∀ x ∈ S, f x ≤ A)
    {p : ℝ} (hp : 0 < p)
    (htilt : ∀ᶠ i in l, ENNReal.ofReal p ≤ (μ i).tilted (fun x => a i * f x) S)
    {b : ℝ} (hb : A - Λ < b) :
    ∀ᶠ i in l, ENNReal.ofReal (Real.exp (-(a i * b))) ≤ μ i S := by
  let ε := (b - (A - Λ)) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hcgf := hΛ.eventually (lt_mem_nhds (sub_lt_self _ hε))
  have hexp := Real.tendsto_exp_atBot.comp (ha.atTop_mul_const_of_neg (neg_lt_zero.2 hε))
  filter_upwards [htilt, hcgf, hexp.eventually (gt_mem_nhds hp),
    hfin, hint, ha.eventually_gt_atTop 0] with i htilt hcgf hexp hfi hint hi
  have hne : μ i ≠ 0 := by
    intro he
    have hzero : (μ i).tilted (fun x => a i * f x) S = 0 := by simp [he]
    exact (ENNReal.ofReal_pos.2 hp).not_ge (hzero ▸ htilt)
  let Z := mgf f (μ i) (a i)
  have hZ : 0 < Z := mgf_pos' hne hint
  have hnum : (∫ x in S, Real.exp (a i * f x) ∂(μ i)) ≤
      Real.exp (a i * A) * (μ i).real S := by
    have hconst : (∫ _ in S, Real.exp (a i * A) ∂(μ i)) =
        Real.exp (a i * A) * (μ i).real S := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on hint.integrableOn (integrableOn_const (measure_ne_top _ _))
      hS fun x hx => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hA x hx) hi.le)
  rw [tilted_apply_eq_ofReal_integral' _ hS, integral_div] at htilt
  have hmass : p * Z ≤ Real.exp (a i * A) * (μ i).real S := by
    have hnonneg : 0 ≤ (∫ x in S, Real.exp (a i * f x) ∂(μ i)) / Z :=
      div_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) hZ.le
    exact ((le_div_iff₀ hZ).1 ((ENNReal.ofReal_le_ofReal_iff hnonneg).1 htilt)).trans hnum
  have hZlower : Real.exp (a i * (Λ - ε)) ≤ Z := by
    rw [← Real.exp_log hZ]
    apply Real.exp_le_exp.2
    have hh : Λ - ε < (a i)⁻¹ * Real.log Z := hcgf
    rw [← div_eq_inv_mul, lt_div_iff₀ hi, mul_comm] at hh
    exact hh.le
  have hreal : Real.exp (-(a i * b)) ≤ (μ i).real S := by
    rw [← mul_le_mul_iff_right₀ (Real.exp_pos (a i * A)), ← Real.exp_add]
    calc
      Real.exp (a i * A + -(a i * b)) ≤ Real.exp (a i * (Λ - ε) + a i * (-ε)) := by
        apply Real.exp_le_exp.2
        refine (show a i * A + -(a i * b) = a i * (A - b) by ring).le.trans ?_
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left ?_ hi.le
        dsimp [ε]
        linarith
      _ ≤ p * Z := by
        rw [Real.exp_add, mul_comm]
        exact mul_le_mul hexp.le hZlower (Real.exp_pos _).le hp.le
      _ ≤ Real.exp (a i * A) * (μ i).real S := hmass
  exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))

section FiniteDimensional

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Λ : (X →L[ℝ] ℝ) → ℝ} {k : X →L[ℝ] ℝ}

private theorem exists_pos_eventually_tilted_measure_le_exp
    (ha : Tendsto a l atTop) (hne : ∀ᶠ i in l, μ i ≠ 0)
    (hint : ∀ᶠ t in 𝓝 k, ∀ᶠ i in l, Integrable (fun y => Real.exp (a i * t y)) (μ i))
    (hΛ : ∀ᶠ (t : X →L[ℝ] ℝ) in 𝓝 k, Tendsto (fun i => (a i)⁻¹ * cgf t (μ i) (a i)) l (𝓝 (Λ t)))
    {x : X} (hd : HasFDerivAt Λ (ContinuousLinearMap.apply ℝ ℝ x) k)
    (t : X →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ᶠ i in l, (μ i).tilted (fun y => a i * k y) {y | t x + δ ≤ t y} ≤
      ENNReal.ofReal (Real.exp (-(a i * c))) := by
  let θ i := (μ i).tilted (fun y => a i * k y)
  have hline : HasDerivAt (fun s : ℝ => Λ (k + s • t)) (t x) 0 := by
    have harg := ((hasDerivAt_id (0 : ℝ)).smul_const t).const_add k
    simpa only [Function.comp_def, id_eq, one_smul, ContinuousLinearMap.apply_apply] using
      hd.comp_hasDerivAt_of_eq 0 harg (by simp)
  have hslope := hline.tendsto_slope_zero_right.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))
  have harg : Tendsto (fun s : ℝ => k + s • t) (𝓝[>] 0) (𝓝 k) := by
    have hc : Continuous (fun s : ℝ => k + s • t) := by fun_prop
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hsl, hi', hΛ'⟩ :=
    (eventually_mem_nhdsWithin.and (hslope.and (harg.eventually (hint.and hΛ)))).exists
  have hgap : Λ (k + s • t) - Λ k < s * (t x + δ) := by
    have hdiv : (Λ (k + s • t) - Λ k) / s < t x + δ := by
      simpa [div_eq_inv_mul] using hsl
    simpa only [mul_comm (t x + δ) s] using (div_lt_iff₀ hs).1 hdiv
  obtain ⟨r, hr, hrs⟩ := exists_between hgap
  have hshift (i : ι) (y : X) : a i * k y + a i * (s • t) y = a i * (k + s • t) y := by
    rw [← mul_add, add_apply]
  have ht : ∀ᶠ i in l, Integrable (fun y => Real.exp (a i * (s • t) y)) (θ i) := by
    filter_upwards [hint.self_of_nhds, hi'] with i hk hks
    rw [integrable_tilted_iff hk]
    simpa only [smul_eq_mul, ← Real.exp_add, hshift] using hks
  have hlim : Tendsto (fun i => (a i)⁻¹ * cgf (s • t) (θ i) (a i)) l
      (𝓝 (Λ (k + s • t) - Λ k)) := by
    refine (hΛ'.sub hΛ.self_of_nhds).congr' ?_
    filter_upwards [hne, hint.self_of_nhds, hi'] with i hn hk hks
    have : NeZero (μ i) := ⟨hn⟩
    rw [← mul_sub, cgf_tilted hk _ _ (by simpa only [hshift] using hks)]
    simp only [cgf, mgf, hshift]
  let c := s * (t x + δ) - r
  refine ⟨c, sub_pos.2 hrs, eventually_measure_le_exp_of_le_cgf ha ht
    ((hlim.eventually (gt_mem_nhds hr)).mono fun _ hi => hi.le) (fun y hy => ?_)⟩
  simpa only [mem_ofPred_eq, c, sub_add_cancel, smul_apply, smul_eq_mul] using
    mul_le_mul_of_nonneg_left hy hs.le

private theorem eventually_tilted_measure_ge_half_of_mem_nhds [FiniteDimensional ℝ X]
    (ha : Tendsto a l atTop) (hne : ∀ᶠ i in l, μ i ≠ 0)
    (hint : ∀ᶠ t in 𝓝 k, ∀ᶠ i in l, Integrable (fun y => Real.exp (a i * t y)) (μ i))
    (hΛ : ∀ᶠ (t : X →L[ℝ] ℝ) in 𝓝 k, Tendsto (fun i => (a i)⁻¹ * cgf t (μ i) (a i)) l (𝓝 (Λ t)))
    {x : X} (hd : HasFDerivAt Λ (ContinuousLinearMap.apply ℝ ℝ x) k)
    {S : Set X} (hSm : MeasurableSet S) (hS : S ∈ 𝓝 x) :
    ∀ᶠ i in l, ENNReal.ofReal (1 / 2) ≤ (μ i).tilted (fun y => a i * k y) S := by
  let J := Fin (Module.finrank ℝ X) × Bool
  obtain ⟨f, -, hcompact⟩ := exists_isCompact_common_sublevel_of_mem_nhds_zero
    (D := (univ : Set (X →L[ℝ] ℝ))) univ_mem
  obtain ⟨R, hR⟩ := (hcompact (fun _ => 1)).isBounded.exists_norm_le
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hS
  let δ := r / (|R| + 1)
  have hden : 0 < |R| + 1 := by positivity
  have hδ : 0 < δ := div_pos hr hden
  let U (j : J) := {y | f j x + δ ≤ f j y}
  have hcover : Sᶜ ⊆ ⋃ j ∈ (Finset.univ : Finset J), U j := by
    intro y hy
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    by_contra hno
    push Not at hno
    have hz : δ⁻¹ • (y - x) ∈ {z | ∀ j, f j z ≤ 1} := by
      intro j
      rw [map_smul, map_sub, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ hδ, one_mul]
      have hj := hno j
      simp only [U, mem_ofPred_eq, not_le] at hj
      linarith
    have hnorm := hR _ hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ), ← div_eq_inv_mul,
      div_le_iff₀ hδ] at hnorm
    have hsmall : R * δ < r := by
      dsimp only [δ]
      rw [← mul_div_assoc, div_lt_iff₀ hden]
      linarith [mul_le_mul_of_nonneg_right (le_abs_self R) hr.le]
    exact hy (hball (by simpa only [Metric.mem_ball, dist_eq_norm] using hnorm.trans_lt hsmall))
  choose c hc hU using fun j : J =>
    exists_pos_eventually_tilted_measure_le_exp ha hne hint hΛ hd (f j) hδ
  obtain ⟨b, hb, hbc⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => 0) hc
  have hcompl := eventually_measure_biUnion_finset_le_exp (s := Finset.univ) ha
    (fun j _ => by simpa only [zero_add] using hbc j) (fun j _ => hU j)
  have hsmall := Real.tendsto_exp_atBot.comp (ha.atTop_mul_const_of_neg (neg_lt_zero.2 hb))
  filter_upwards [hne, hint.self_of_nhds, hcompl,
    hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hn hk hi hs
  let θ := (μ i).tilted (fun y => a i * k y)
  have : NeZero (μ i) := ⟨hn⟩
  have : IsProbabilityMeasure θ := isProbabilityMeasure_tilted hk
  have hhalf : θ Sᶜ ≤ ENNReal.ofReal (1 / 2) :=
    ((measure_mono hcover).trans hi).trans
      (ENNReal.ofReal_le_ofReal (by simpa only [Function.comp_apply, mul_neg] using hs.le))
  have hle : (1 : ℝ≥0∞) ≤ θ S + ENNReal.ofReal (1 / 2) :=
    (prob_add_prob_compl (μ := θ) hSm).symm.le.trans (add_le_add_right hhalf _)
  have hone : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [hone] at hle
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hle

/-- The Gärtner–Ellis lower bound at a point represented by the derivative of the limiting
scaled CGF. Finitely many signed coordinate tests control the tilted law on a neighborhood.
The moment and convergence hypotheses are local to the tilt. -/
theorem eventually_exp_le_measure_isOpen_of_hasFDerivAt_cgf_dual
    [FiniteDimensional ℝ X] [OpensMeasurableSpace X]
    (ha : Tendsto a l atTop) (hfin : ∀ᶠ i in l, IsFiniteMeasure (μ i))
    (hne : ∀ᶠ i in l, μ i ≠ 0)
    (hint : ∀ᶠ t in 𝓝 k, ∀ᶠ i in l, Integrable (fun y => Real.exp (a i * t y)) (μ i))
    (hΛ : ∀ᶠ (t : X →L[ℝ] ℝ) in 𝓝 k, Tendsto (fun i => (a i)⁻¹ * cgf t (μ i) (a i)) l (𝓝 (Λ t)))
    {x : X} (hd : HasFDerivAt Λ (ContinuousLinearMap.apply ℝ ℝ x) k)
    {G : Set X} (hG : IsOpen G) (hx : x ∈ G) {b : ℝ} (hb : k x - Λ k < b) :
    ∀ᶠ i in l, ENNReal.ofReal (Real.exp (-(a i * b))) ≤ μ i G := by
  obtain ⟨A, hxA, hAb⟩ := exists_between (show k x < b + Λ k by linarith)
  let S := G ∩ {y | k y < A}
  have ho : IsOpen S := hG.inter (isOpen_lt k.continuous continuous_const)
  have hS : S ∈ 𝓝 x := ho.mem_nhds ⟨hx, hxA⟩
  have ht := eventually_tilted_measure_ge_half_of_mem_nhds ha hne hint hΛ hd ho.measurableSet hS
  exact (eventually_exp_le_measure_of_tilted_ge ha hfin hint.self_of_nhds hΛ.self_of_nhds
    ho.measurableSet (fun _ hy => hy.2.le) (by norm_num) ht (show A - Λ k < b by linarith)).mono
    fun _ hi => hi.trans (measure_mono inter_subset_left)

open scoped RealInnerProductSpace in
private theorem hasFDerivAt_neg_inner_add_const_mul_norm_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : H) (ε : ℝ) (t : H) :
    HasFDerivAt (fun t => -⟪x, t⟫ + ε * ‖t‖ ^ 2) (-(innerSL ℝ x) + ε • (2 • innerSL ℝ t)) t :=
  (innerSL ℝ x).hasFDerivAt.neg.add ((hasStrictFDerivAt_norm_sq t).hasFDerivAt.const_mul ε)

open scoped RealInnerProductSpace in
/-- If `⟪k, x⟫ - L k` is bounded above, then `L t - ⟪x, t⟫ + ε ‖t‖²` has a minimum over the set
where `L` is finite, and the minimum is at most `L 0`. -/
private theorem exists_isMinOn_toReal_add_neg_inner_add_const_mul_norm_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    {L : H → EReal} (hlsc : LowerSemicontinuous L) (hbot : ∀ k, L k ≠ ⊥) (h0 : L 0 ≠ ⊤)
    {x : H} {b : ℝ} (hb : ∀ k, L k ≠ ⊤ → ⟪k, x⟫ - (L k).toReal < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, L k ≠ ⊤ ∧ (L k).toReal + (-⟪x, k⟫ + ε * ‖k‖ ^ 2) ≤ (L 0).toReal ∧
      IsMinOn (fun t => (L t).toReal + (-⟪x, t⟫ + ε * ‖t‖ ^ 2)) {t | L t ≠ ⊤} k := by
  have hC : 0 < (L 0).toReal + b := by
    have hh := hb 0 h0
    simp at hh
    linarith
  let q (t : H) := -⟪x, t⟫ + ε * ‖t‖ ^ 2
  have hq : Continuous q := continuous_iff_continuousAt.2 fun t =>
    (hasFDerivAt_neg_inner_add_const_mul_norm_sq x ε t).continuousAt
  let f (t : H) := L t + (q t : EReal)
  have hfc : LowerSemicontinuous f := hlsc.add'
    (continuous_coe_real_ereal.comp hq).lowerSemicontinuous
    fun _ => EReal.continuousAt_add (.inr (by simp)) (.inr (by simp))
  have hf (t : H) (ht : L t ≠ ⊤) : f t = (((L t).toReal + q t : ℝ) : EReal) := by
    rw [EReal.coe_add, EReal.coe_toReal ht (hbot t)]
  have hf0 : f 0 = ((L 0).toReal : EReal) := by rw [hf 0 h0]; simp [q]
  let R := Real.sqrt (((L 0).toReal + b) / ε)
  have hR : R ^ 2 = ((L 0).toReal + b) / ε := Real.sq_sqrt (div_nonneg hC.le hε.le)
  have hR₀ : 0 ≤ R := Real.sqrt_nonneg _
  have hball₀ := Metric.mem_closedBall_self (x := (0 : H)) hR₀
  obtain ⟨k, -, hk⟩ := (hfc.lowerSemicontinuousOn _).exists_isMinOn ⟨0, hball₀⟩
    (isCompact_closedBall 0 R)
  have hmin := (hk hball₀).trans_eq hf0
  have hkfin : L k ≠ ⊤ := by
    intro ht
    have htop : f k = ⊤ := by simp [f, ht]
    rw [htop] at hmin
    exact EReal.coe_ne_top _ (top_le_iff.1 hmin)
  rw [hf k hkfin, EReal.coe_le_coe_iff] at hmin
  refine ⟨k, hkfin, hmin, fun t ht => ?_⟩
  by_cases hRt : t ∈ Metric.closedBall (0 : H) R
  · have hm := isMinOn_iff.1 hk t hRt
    rwa [hf k hkfin, hf t ht, EReal.coe_le_coe_iff] at hm
  · refine hmin.trans ?_
    have hn : R ≤ ‖t‖ := (not_le.1 (show ¬ ‖t‖ ≤ R by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hRt)).le
    have hsq := (sq_le_sq₀ hR₀ (norm_nonneg t)).2 hn
    rw [hR, div_le_iff₀ hε, mul_comm] at hsq
    dsimp [q]
    rw [real_inner_comm t x]
    linarith [hb t ht]

open scoped RealInnerProductSpace in
private theorem exists_hasFDerivAt_innerSL_of_forall_lt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    {L : H → EReal} (hlsc : LowerSemicontinuous L) (hbot : ∀ k, L k ≠ ⊥) (h0 : L 0 ≠ ⊤)
    (hd : DifferentiableOn ℝ (fun k => (L k).toReal) (interior {k | L k ≠ ⊤}))
    {x : H} {b : ℝ} (hb : ∀ k, L k ≠ ⊤ → ⟪k, x⟫ - (L k).toReal < b)
    (hminInterior : ∀ ε > 0, ∀ k, L k ≠ ⊤ →
      IsMinOn (fun t => (L t).toReal + (-⟪x, t⟫ + ε * ‖t‖ ^ 2)) {t | L t ≠ ⊤} k →
      k ∈ interior {t | L t ≠ ⊤})
    {S : Set H} (hS : S ∈ 𝓝 x) :
    ∃ k y, k ∈ interior {t | L t ≠ ⊤} ∧ y ∈ S ∧
      HasFDerivAt (fun t => (L t).toReal) (innerSL ℝ y) k ∧ ⟪k, y⟫ - (L k).toReal < b := by
  have hC : 0 < (L 0).toReal + b := by
    have hh := hb 0 h0
    rw [inner_zero_left] at hh
    linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hS
  let ε := δ ^ 2 / (4 * ((L 0).toReal + b))
  have hε : 0 < ε := div_pos (sq_pos_of_pos hδ) (by positivity)
  obtain ⟨k, hkfin, hmin, hmin'⟩ :=
    exists_isMinOn_toReal_add_neg_inner_add_const_mul_norm_sq hlsc hbot h0 hb hε
  have hki := hminInterior ε hε k hkfin hmin'
  have hn := isOpen_interior.mem_nhds hki
  have hd' := ((hd k hki).differentiableAt hn).hasFDerivAt
  have hminLocal := hmin'.isLocalMinOn.isLocalMin (mem_of_superset hn interior_subset)
  have hzero := hminLocal.hasFDerivAt_eq_zero
    (hd'.add (hasFDerivAt_neg_inner_add_const_mul_norm_sq x ε k))
  let y := x - (2 * ε) • k
  have hdy : HasFDerivAt (fun t => (L t).toReal) (innerSL ℝ y) k := by
    have he : fderiv ℝ (fun t => (L t).toReal) k = innerSL ℝ y := by
      rw [add_eq_zero_iff_eq_neg] at hzero
      rw [hzero]
      ext z
      simp only [y, add_apply, neg_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
        inner_sub_left, real_inner_smul_left]
      ring
    exact he ▸ hd'
  have hquad : ε * ‖k‖ ^ 2 < (L 0).toReal + b := by
    rw [real_inner_comm k x] at hmin
    linarith [hb k hkfin]
  refine ⟨k, y, hki, hball ?_, hdy, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, show y - x = -((2 * ε) • k) by simp [y],
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply (sq_lt_sq₀ (by positivity) hδ.le).1
    calc
      (2 * ε * ‖k‖) ^ 2 = (4 * ε) * (ε * ‖k‖ ^ 2) := by ring
      _ < (4 * ε) * ((L 0).toReal + b) := mul_lt_mul_of_pos_left hquad (by positivity)
      _ = δ ^ 2 := by dsimp [ε]; field_simp
  · dsimp only [y]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith [hb k hkfin, mul_nonneg (show 0 ≤ 2 * ε by positivity) (sq_nonneg ‖k‖)]

omit [MeasurableSpace X] in
private theorem hasFDerivAt_apply_symm_of_comp_equiv_dual
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e : X ≃L[ℝ] H)
    {p : H ≃L[ℝ] (X →L[ℝ] ℝ)} (hp : ∀ t z, p t z = inner ℝ t (e z)) {F : (X →L[ℝ] ℝ) → ℝ}
    {t y : H} (h : HasFDerivAt (fun u => F (p u)) (innerSL ℝ y) t) :
    HasFDerivAt F (ContinuousLinearMap.apply ℝ ℝ (e.symm y)) (p t) := by
  have he : (innerSL ℝ y).comp p.symm.toContinuousLinearMap =
      ContinuousLinearMap.apply ℝ ℝ (e.symm y) := by
    ext u
    obtain ⟨v, rfl⟩ := p.surjective u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.apply_apply, hp,
      ContinuousLinearEquiv.apply_symm_apply, innerSL_apply_apply, real_inner_comm y v]
  have h' : HasFDerivAt (fun u => F (p u)) (innerSL ℝ y) (p.symm (p t)) := by
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hh := h'.comp (p t) p.symm.toContinuousLinearMap.hasFDerivAt
  rw [he] at hh
  convert hh using 1
  ext u
  simp

private theorem eventually_exp_le_measure_isOpen_of_isMinOn_mem_interior_cgf_dual
    [FiniteDimensional ℝ X] [OpensMeasurableSpace X] {L : (X →L[ℝ] ℝ) → EReal}
    (ha : Tendsto a l atTop) (hne : ∀ᶠ i in l, μ i ≠ 0)
    (h0 : (0 : X →L[ℝ] ℝ) ∈ interior {t | L t ≠ ⊤})
    (hint : ∀ t ∈ interior {t | L t ≠ ⊤}, ∀ᶠ i in l,
      Integrable (fun y => Real.exp (a i * t y)) (μ i))
    (hΛ : ∀ t ∈ interior {t | L t ≠ ⊤},
      Tendsto (fun i => (a i)⁻¹ * cgf t (μ i) (a i)) l (𝓝 (L t).toReal))
    (hlsc : LowerSemicontinuous L) (hbot : ∀ t, L t ≠ ⊥)
    (hd : DifferentiableOn ℝ (fun t => (L t).toReal) (interior {t | L t ≠ ⊤}))
    (hminInterior : ∀ {t : X →L[ℝ] ℝ} {g : (X →L[ℝ] ℝ) → ℝ}, L t ≠ ⊤ →
      DifferentiableAt ℝ g t → IsMinOn (g + fun u => (L u).toReal) {u | L u ≠ ⊤} t →
      t ∈ interior {u | L u ≠ ⊤})
    {G : Set X} (hG : IsOpen G) {x : X} (hx : x ∈ G) {b : ℝ}
    (hb : ∀ t, L t ≠ ⊤ → t x - (L t).toReal < b) :
    ∀ᶠ i in l, ENNReal.ofReal (Real.exp (-(a i * b))) ≤ μ i G := by
  let J := Fin (Module.finrank ℝ X)
  let H := EuclideanSpace ℝ J
  let e : X ≃L[ℝ] H := (Module.finBasis ℝ X).equivFunL.trans (EuclideanSpace.equiv J ℝ).symm
  let p : H ≃L[ℝ] (X →L[ℝ] ℝ) := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.arrowCongr e.symm (ContinuousLinearEquiv.refl ℝ ℝ))
  have hp (t : H) (z : X) : p t z = inner ℝ t (e z) := rfl
  have hI : p ⁻¹' interior {t | L t ≠ ⊤} = interior {t | L (p t) ≠ ⊤} :=
    p.isOpenMap.preimage_interior_eq_interior_preimage p.continuous _
  have hdH : DifferentiableOn ℝ (fun t => (L (p t)).toReal) (interior {t | L (p t) ≠ ⊤}) := by
    rw [← hI]
    exact hd.comp p.differentiable.differentiableOn (mapsTo_preimage _ _)
  have hS : e.symm ⁻¹' G ∈ 𝓝 (e x) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hG.mem_nhds hx)
  have hminH (ε : ℝ) (t : H) (ht : L (p t) ≠ ⊤) (hm :
      IsMinOn (fun u : H => (L (p u)).toReal + (-inner ℝ (e x) u + ε * ‖u‖ ^ 2))
        {u | L (p u) ≠ ⊤} t) : t ∈ interior {u | L (p u) ≠ ⊤} := by
    rw [← hI]
    let g (u : X →L[ℝ] ℝ) := -inner ℝ (e x) (p.symm u) + ε * ‖p.symm u‖ ^ 2
    have hg : DifferentiableAt ℝ g (p t) := by
      have hq : Differentiable ℝ (fun v : H => -inner ℝ (e x) v + ε * ‖v‖ ^ 2) :=
        fun v => (hasFDerivAt_neg_inner_add_const_mul_norm_sq (e x) ε v).differentiableAt
      exact (hq.comp p.symm.differentiable) (p t)
    refine hminInterior ht hg fun u hu => ?_
    have h := isMinOn_iff.1 hm (p.symm u) (by simpa using hu)
    change g (p t) + (L (p t)).toReal ≤ g u + (L u).toReal
    simpa only [g, ContinuousLinearEquiv.symm_apply_apply,
      add_comm ((L u).toReal), add_comm ((L (p t)).toReal),
      ContinuousLinearEquiv.apply_symm_apply] using h
  obtain ⟨t, y, ht, hy, hty, hgap⟩ :=
    exists_hasFDerivAt_innerSL_of_forall_lt (L := L ∘ p) (hlsc.comp p.continuous)
      (fun u => hbot (p u)) (by simpa using interior_subset h0) hdH
      (fun u hu => hb (p u) hu) (fun ε _ u => hminH ε u) hS
  have hti : p t ∈ interior {t | L t ≠ ⊤} := by
    change t ∈ p ⁻¹' interior {t | L t ≠ ⊤}
    rwa [hI]
  have htn := isOpen_interior.mem_nhds hti
  have htd := hasFDerivAt_apply_symm_of_comp_equiv_dual e hp (F := fun u => (L u).toReal) hty
  have hfin : ∀ᶠ i in l, IsFiniteMeasure (μ i) := (hint 0 h0).mono fun i hi =>
    (integrable_const_iff_isFiniteMeasure one_ne_zero).1 (by simpa using hi)
  exact eventually_exp_le_measure_isOpen_of_hasFDerivAt_cgf_dual ha hfin hne
    (eventually_of_mem htn hint) (eventually_of_mem htn hΛ) htd hG hy
    (by simpa only [hp, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hgap)

/-- The Gärtner–Ellis open-set lower bound on a finite-dimensional real normed space.
A finite, everywhere differentiable scaled CGF limit gives the bound at every point
of finite rate, including boundary points outside the range of the derivative. -/
theorem eventually_exp_le_measure_isOpen_of_differentiable_cgf_dual
    [FiniteDimensional ℝ X] [OpensMeasurableSpace X]
    (ha : Tendsto a l atTop) (hne : ∀ᶠ i in l, μ i ≠ 0)
    (hint : ∀ t : X →L[ℝ] ℝ, ∀ᶠ i in l, Integrable (fun y => Real.exp (a i * t y)) (μ i))
    (hΛ : ∀ t : X →L[ℝ] ℝ,
      Tendsto (fun i => (a i)⁻¹ * cgf t (μ i) (a i)) l (𝓝 (Λ t)))
    (hd : Differentiable ℝ Λ) {G : Set X} (hG : IsOpen G) {x : X} (hx : x ∈ G) {b : ℝ}
    (hb : (⨆ t : X →L[ℝ] ℝ, ((t x - Λ t : ℝ) : EReal)) < (b : EReal)) :
    ∀ᶠ i in l, ENNReal.ofReal (Real.exp (-(a i * b))) ≤ μ i G := by
  refine eventually_exp_le_measure_isOpen_of_isMinOn_mem_interior_cgf_dual
    (L := fun t => (Λ t : EReal)) ha hne (by simp) (fun t _ => hint t)
    (fun t _ => by simpa using hΛ t)
    (continuous_coe_real_ereal.comp hd.continuous).lowerSemicontinuous
    (fun _ => EReal.coe_ne_bot _) (by simpa using hd.differentiableOn)
    (fun _ _ _ => by simp) hG hx (fun t _ => ?_)
  simpa only [EReal.toReal_coe] using EReal.coe_lt_coe_iff.1
    ((le_iSup (fun t : X →L[ℝ] ℝ => ((t x - Λ t : ℝ) : EReal)) t).trans_lt hb)

/-- The Gärtner–Ellis open-set lower bound with a possibly proper effective domain.
The finite part of the lower semicontinuous limit is convex and differentiable
on the interior of its effective domain. Steepness is used at finite boundary points.
Moment convergence and exponential integrability are needed only at interior slopes. -/
theorem eventually_exp_le_measure_isOpen_of_tendsto_norm_fderiv_cgf_dual
    [FiniteDimensional ℝ X] [OpensMeasurableSpace X] {L : (X →L[ℝ] ℝ) → EReal}
    (ha : Tendsto a l atTop) (hne : ∀ᶠ i in l, μ i ≠ 0)
    (h0 : (0 : X →L[ℝ] ℝ) ∈ interior {t | L t ≠ ⊤})
    (hint : ∀ t ∈ interior {t | L t ≠ ⊤}, ∀ᶠ i in l,
      Integrable (fun y => Real.exp (a i * t y)) (μ i))
    (hΛ : ∀ t ∈ interior {t | L t ≠ ⊤},
      Tendsto (fun i => (a i)⁻¹ * cgf t (μ i) (a i)) l (𝓝 (L t).toReal))
    (hlsc : LowerSemicontinuous L) (hbot : ∀ t, L t ≠ ⊥)
    (hc : ConvexOn ℝ {t | L t ≠ ⊤} (fun t => (L t).toReal))
    (hd : DifferentiableOn ℝ (fun t => (L t).toReal) (interior {t | L t ≠ ⊤}))
    (hsteep : ∀ t, L t ≠ ⊤ → t ∉ interior {u | L u ≠ ⊤} →
      Tendsto (fun u => ‖fderiv ℝ (fun v => (L v).toReal) u‖) (𝓝[interior {u | L u ≠ ⊤}] t) atTop)
    {G : Set X} (hG : IsOpen G) {x : X} (hx : x ∈ G) {b : ℝ}
    (hb : (⨆ t : X →L[ℝ] ℝ, (t x : EReal) - L t) < (b : EReal)) :
    ∀ᶠ i in l, ENNReal.ofReal (Real.exp (-(a i * b))) ≤ μ i G := by
  refine eventually_exp_le_measure_isOpen_of_isMinOn_mem_interior_cgf_dual
    ha hne h0 hint hΛ hlsc hbot hd (fun {t g} ht hg hm => ?_) hG hx (fun t ht => ?_)
  · have hsub : HasSubgradientWithinAt (g + fun u => (L u).toReal) 0 {u | L u ≠ ⊤} t :=
        (hasSubgradientWithinAt_zero_iff_isMinOn (R := ℝ)).2 hm
    have hs := hsub.sub_of_hasFDerivWithinAt hg.hasFDerivAt.hasFDerivWithinAt hc ht
    by_contra hti
    exact hs.not_tendsto_norm_fderiv_atTop ht hc ⟨0, h0⟩ hd (hsteep t ht hti)
  · apply EReal.coe_lt_coe_iff.1
    rw [EReal.coe_sub, EReal.coe_toReal ht (hbot t)]
    exact (le_iSup (fun t : X →L[ℝ] ℝ => (t x : EReal) - L t) t).trans_lt hb

end FiniteDimensional

section Real

variable {ν : ι → Measure ℝ} {Λ : ℝ → ℝ}

local notation "rate" => fun x : ℝ => ⨆ t : ℝ, ((t * x - Λ t : ℝ) : EReal)

private theorem coe_continuousLinearMap_real_eq_mul (f : ℝ →L[ℝ] ℝ) :
    (f : ℝ → ℝ) = fun x => f 1 * x := by
  ext x
  calc
    f x = f (x • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
    _ = f 1 * x := by rw [f.map_smul, smul_eq_mul, mul_comm]

private theorem iSup_apply_sub_eq_iSup_mul_sub (x : ℝ) :
    (⨆ f : ℝ →L[ℝ] ℝ, ((f x - Λ (f 1) : ℝ) : EReal)) = rate x := by
  apply le_antisymm
  · refine iSup_le fun f => ?_
    have he := congrFun (coe_continuousLinearMap_real_eq_mul f) x
    exact he ▸ le_iSup (fun t => ((t * x - Λ t : ℝ) : EReal)) (f 1)
  · refine iSup_le fun t => ?_
    simpa using (le_iSup (fun f : ℝ →L[ℝ] ℝ => ((f x - Λ (f 1) : ℝ) : EReal))
      (t • ContinuousLinearMap.id ℝ ℝ))

/-- The Gärtner–Ellis closed-set upper bound from a finite scaled CGF limit on the real line.
The test slopes `1` and `-1` control the two tails and give exponential tightness. -/
theorem eventually_measure_isClosed_le_exp_of_tendsto_cgf (ha : Tendsto a l atTop)
    (hint : ∀ t : ℝ, ∀ᶠ i in l, Integrable (fun x : ℝ => Real.exp ((a i * t) * x)) (ν i))
    (hΛ : ∀ t : ℝ, Tendsto (fun i => (a i)⁻¹ * cgf id (ν i) (a i * t)) l
      (𝓝 (Λ t)))
    {F : Set ℝ} (hF : IsClosed F) {b : ℝ} (hb : (b : EReal) < ⨅ x ∈ F, rate x) :
    ∀ᶠ i in l, ν i F ≤ ENNReal.ofReal (Real.exp (-(a i * b))) := by
  apply eventually_measure_isClosed_le_exp_of_tendsto_cgf_dual (Λ := fun f => Λ (f 1)) ha
  · intro f
    rw [coe_continuousLinearMap_real_eq_mul f]
    simpa only [mul_assoc] using hint (f 1)
  · intro f
    rw [coe_continuousLinearMap_real_eq_mul f]
    simpa only [cgf, mgf, id_eq, mul_assoc, mul_one] using hΛ (f 1)
  · exact hF
  · simpa only [iSup_apply_sub_eq_iSup_mul_sub] using hb

/-- Normalization at slope zero makes the Gärtner–Ellis rate nonnegative. Only convergence
at that slope is needed for this conclusion. -/
theorem iSup_mul_sub_nonneg_of_tendsto_cgf_zero [l.NeBot]
    (hprob : ∀ᶠ i in l, IsProbabilityMeasure (ν i))
    (hΛ : Tendsto (fun i => (a i)⁻¹ * cgf id (ν i) 0) l (𝓝 (Λ 0))) (x : ℝ) :
    0 ≤ rate x := by
  have hlim : Tendsto (fun i => (a i)⁻¹ * cgf (0 : ℝ → ℝ) (ν i) (a i)) l (𝓝 (Λ 0)) :=
    hΛ.congr (fun i => by rw [cgf_zero', cgf_zero_fun])
  have h := iSup_apply_sub_nonneg_of_tendsto_cgf_dual_zero
    (L := fun f : ℝ →L[ℝ] ℝ => (Λ (f 1) : EReal)) hprob
    (continuous_coe_real_ereal.continuousAt.tendsto.comp hlim) x
  simpa only [← EReal.coe_sub, iSup_apply_sub_eq_iSup_mul_sub] using h

/-- The Legendre–Fenchel transform of a finite real function has compact real sublevel sets.
The slopes `1` and `-1` bound the sublevel set, and the supremum of the continuous affine
functions is lower semicontinuous. -/
theorem isCompact_sublevel_iSup_mul_sub (Λ : ℝ → ℝ) (c : ℝ) :
    IsCompact {x : ℝ | (⨆ t : ℝ, ((t * x - Λ t : ℝ) : EReal)) ≤ (c : EReal)} := by
  simpa only [iSup_subtype, mem_univ, iSup_pos, iSup_apply_sub_eq_iSup_mul_sub] using
    isCompact_sublevel_iSup_apply_sub (X := ℝ) (D := univ) univ_mem (fun f => Λ (f 1)) c

/-- The Gärtner–Ellis lower bound at a derivative of the limiting scaled CGF.
The other slopes are used only for the moment limits in a neighbourhood of the tilt.
No differentiability away from the tilt is required. -/
theorem eventually_exp_le_measure_isOpen_of_hasDerivAt_cgf (ha : Tendsto a l atTop)
    (hprob : ∀ᶠ i in l, IsProbabilityMeasure (ν i))
    {k : ℝ}
    (hint : ∀ᶠ t in 𝓝 k, ∀ᶠ i in l, Integrable (fun x : ℝ => Real.exp ((a i * t) * x)) (ν i))
    (hΛ : ∀ᶠ t in 𝓝 k, Tendsto (fun i => (a i)⁻¹ * cgf id (ν i) (a i * t)) l (𝓝 (Λ t)))
    {x : ℝ} (hd : HasDerivAt Λ x k) {G : Set ℝ} (hG : IsOpen G) (hx : x ∈ G)
    {b : ℝ} (hb : k * x - Λ k < b) :
    ∀ᶠ i in l, ENNReal.ofReal (Real.exp (-(a i * b))) ≤ ν i G := by
  let t : ℝ →L[ℝ] ℝ := k • ContinuousLinearMap.id ℝ ℝ
  let ev := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have ht : ev t = k := by simp [ev, t, ContinuousLinearMap.apply_apply]
  have hev : Tendsto ev (𝓝 t) (𝓝 k) := ht ▸ ev.continuous.continuousAt
  have hd' : HasFDerivAt (fun f => Λ (ev f)) (ContinuousLinearMap.apply ℝ ℝ x) t := by
    have h := (show HasDerivAt Λ x (ev t) from ht.symm ▸ hd).hasFDerivAt.comp t ev.hasFDerivAt
    have he : ContinuousLinearMap.toSpanSingleton ℝ x ∘L ev =
        ContinuousLinearMap.apply ℝ ℝ x := by
      ext f
      change f 1 * x = f x
      exact (congrFun (coe_continuousLinearMap_real_eq_mul f) x).symm
    rw [he] at h
    exact h
  refine eventually_exp_le_measure_isOpen_of_hasFDerivAt_cgf_dual ha
    (hprob.mono fun _ hp => by have := hp; infer_instance)
    (hprob.mono fun _ hp => by have := hp; exact MeasureTheory.IsProbabilityMeasure.ne_zero _)
    ?_ ?_ hd' hG hx ?_
  · filter_upwards [hev.eventually hint] with f hf
    rw [coe_continuousLinearMap_real_eq_mul f]
    simpa only [mul_assoc, ev, ContinuousLinearMap.apply_apply] using hf
  · filter_upwards [hev.eventually hΛ] with f hf
    rw [coe_continuousLinearMap_real_eq_mul f]
    simpa only [cgf, mgf, id_eq, mul_assoc, ev, ContinuousLinearMap.apply_apply] using hf
  · simpa [t, ht, smul_eq_mul] using hb

/-- The Gärtner–Ellis open-set lower bound when the finite limiting scaled CGF is differentiable
on all of `ℝ`. A quadratic perturbation approximates points of finite rate by derivative
values, including finite-rate boundary points that need not themselves be derivative values. -/
theorem eventually_exp_le_measure_isOpen_of_differentiable_cgf (ha : Tendsto a l atTop)
    (hν : ∀ᶠ i in l, ν i ≠ 0)
    (hint : ∀ t : ℝ, ∀ᶠ i in l, Integrable (fun x : ℝ => Real.exp ((a i * t) * x)) (ν i))
    (hΛ : ∀ t : ℝ, Tendsto (fun i => (a i)⁻¹ * cgf id (ν i) (a i * t)) l
      (𝓝 (Λ t)))
    (hd : Differentiable ℝ Λ) {G : Set ℝ} (hG : IsOpen G) {x b : ℝ} (hx : x ∈ G)
    (hb : rate x < (b : EReal)) :
    ∀ᶠ i in l, ENNReal.ofReal (Real.exp (-(a i * b))) ≤ ν i G := by
  let ev := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  refine eventually_exp_le_measure_isOpen_of_differentiable_cgf_dual
    (Λ := fun f => Λ (ev f)) ha hν (fun f => ?_) (fun f => ?_) (hd.comp ev.differentiable) hG hx ?_
  · rw [coe_continuousLinearMap_real_eq_mul f]
    simpa only [mul_assoc] using hint (f 1)
  · rw [coe_continuousLinearMap_real_eq_mul f]
    simpa only [cgf, mgf, id_eq, mul_assoc, ev, ContinuousLinearMap.apply_apply] using hΛ (f 1)
  · simpa only [ev, ContinuousLinearMap.apply_apply, iSup_apply_sub_eq_iSup_mul_sub] using hb

end Real

end ProbabilityTheory
