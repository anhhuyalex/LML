/-
Copyright (c) 2026 The Tau Ceti contributors and LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted
public import Mathlib.Analysis.Calculus.Deriv.Slope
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
  have hcgf (f : X →L[ℝ] ℝ) (r : ℝ) (hr : Λ f < r) :
      ∀ᶠ i in l, (a i)⁻¹ * cgf f (μ i) (a i) ≤ r :=
    ((hΛ f).eventually (gt_mem_nhds hr)).mono fun _ hi => hi.le
  refine eventually_measure_isClosed_le_exp_of_cgf_of_exponentiallyTight ha
    (fun f : X →L[ℝ] ℝ => f.continuous.lowerSemicontinuous) hint hcgf (fun c => ?_) hF hb
  let e := (Module.finBasis ℝ X).equivFunL
  let J := Fin (Module.finrank ℝ X)
  let g (j : J) : X →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp e.toContinuousLinearMap
  let f (j : J × Bool) : X →L[ℝ] ℝ := if j.2 then g j.1 else -g j.1
  refine exists_isCompact_eventually_measure_compl_le_exp_of_cgf ha
    (fun j => hint (f j)) (fun j => hcgf (f j)) (fun r => ?_) c
  let K : Set (J → ℝ) := Set.pi univ (fun j => Icc (-(r (j, false))) (r (j, true)))
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have he : {x : X | ∀ j : J × Bool, f j x ≤ r j} = e.symm '' K := by
    ext x
    rw [ContinuousLinearEquiv.image_symm_eq_preimage]
    constructor
    · intro hx
      exact fun j _ => ⟨by
        have h := hx (j, false)
        change -(e x j) ≤ r (j, false) at h
        linarith, hx (j, true)⟩
    · rintro hx ⟨j, v⟩
      have hj := hx j (mem_univ j)
      cases v
      · change -(e x j) ≤ r (j, false)
        linarith [hj.1]
      · exact hj.2
  rw [he]
  exact hK.image e.symm.continuous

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

section Real

variable {ν : ι → Measure ℝ} {Λ : ℝ → ℝ}

local notation "rate" => fun x : ℝ => ⨆ t : ℝ, ((t * x - Λ t : ℝ) : EReal)

/-- The Gärtner–Ellis closed-set upper bound from a finite scaled CGF limit on the real line.
The test slopes `1` and `-1` control the two tails and give exponential tightness. -/
theorem eventually_measure_isClosed_le_exp_of_tendsto_cgf (ha : Tendsto a l atTop)
    (hint : ∀ t : ℝ, ∀ᶠ i in l, Integrable (fun x : ℝ => Real.exp ((a i * t) * x)) (ν i))
    (hΛ : ∀ t : ℝ, Tendsto (fun i => (a i)⁻¹ * cgf id (ν i) (a i * t)) l
      (𝓝 (Λ t)))
    {F : Set ℝ} (hF : IsClosed F) {b : ℝ} (hb : (b : EReal) < ⨅ x ∈ F, rate x) :
    ∀ᶠ i in l, ν i F ≤ ENNReal.ofReal (Real.exp (-(a i * b))) := by
  have he (f : ℝ →L[ℝ] ℝ) (x : ℝ) : f x = f 1 * x := by
    calc
      f x = f (x • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
      _ = f 1 * x := by rw [f.map_smul, smul_eq_mul, mul_comm]
  have hrate (x : ℝ) : (⨆ f : ℝ →L[ℝ] ℝ, ((f x - Λ (f 1) : ℝ) : EReal)) = rate x := by
    apply le_antisymm
    · refine iSup_le fun f => ?_
      rw [he]
      exact le_iSup (fun t => ((t * x - Λ t : ℝ) : EReal)) _
    · refine iSup_le fun t => ?_
      simpa using (le_iSup (fun f : ℝ →L[ℝ] ℝ => ((f x - Λ (f 1) : ℝ) : EReal))
        (t • ContinuousLinearMap.id ℝ ℝ))
  apply eventually_measure_isClosed_le_exp_of_tendsto_cgf_dual (Λ := fun f => Λ (f 1)) ha
  · intro f
    have hf : (f : ℝ → ℝ) = fun x => f 1 * x := funext (he f)
    rw [hf]
    simpa only [mul_assoc] using hint (f 1)
  · intro f
    have hf : (f : ℝ → ℝ) = fun x => f 1 * x := funext (he f)
    change Tendsto (fun i => (a i)⁻¹ * cgf (f : ℝ → ℝ) (ν i) (a i)) l (𝓝 (Λ (f 1)))
    rw [hf]
    simpa only [cgf, mgf, id_eq, mul_assoc, mul_one] using hΛ (f 1)
  · exact hF
  · simpa only [hrate] using hb

/-- Normalization at slope zero makes the Gärtner–Ellis rate nonnegative. Only convergence
at that slope is needed for this conclusion. -/
theorem iSup_mul_sub_nonneg_of_tendsto_cgf_zero [l.NeBot]
    (hprob : ∀ᶠ i in l, IsProbabilityMeasure (ν i))
    (hΛ : Tendsto (fun i => (a i)⁻¹ * cgf id (ν i) 0) l (𝓝 (Λ 0))) (x : ℝ) :
    0 ≤ rate x := by
  have hconst : Tendsto (fun i => (a i)⁻¹ * cgf id (ν i) 0) l (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hprob] with i hp
    have := hp
    simp [cgf_zero]
  have hzero : Λ 0 = 0 := tendsto_nhds_unique hΛ hconst
  simpa only [zero_mul, hzero, sub_zero, EReal.coe_zero] using
    (le_iSup (fun t : ℝ => ((t * x - Λ t : ℝ) : EReal)) 0)

/-- The Legendre–Fenchel transform of a finite real function has compact real sublevel sets.
The slopes `1` and `-1` bound the sublevel set, and the supremum of the continuous affine
functions is lower semicontinuous. -/
theorem isCompact_sublevel_iSup_mul_sub (Λ : ℝ → ℝ) (c : ℝ) :
    IsCompact {x : ℝ | (⨆ t : ℝ, ((t * x - Λ t : ℝ) : EReal)) ≤ (c : EReal)} := by
  have hlsc : LowerSemicontinuous (fun x : ℝ => ⨆ t : ℝ, ((t * x - Λ t : ℝ) : EReal)) :=
    lowerSemicontinuous_iSup fun t =>
      (continuous_coe_real_ereal.comp ((continuous_const.mul continuous_id).sub
        continuous_const)).lowerSemicontinuous
  refine (isCompact_Icc (a := -(c + Λ (-1))) (b := c + Λ 1)).of_isClosed_subset
    (hlsc.isClosed_preimage _) ?_
  intro x hx
  have h (t : ℝ) : t * x - Λ t ≤ c := EReal.coe_le_coe_iff.1
    ((le_iSup (fun t => ((t * x - Λ t : ℝ) : EReal)) t).trans hx)
  exact (show x ∈ Icc (-(c + Λ (-1))) (c + Λ 1) from
    ⟨by linarith [h (-1)], by linarith [h 1]⟩)

private theorem eventually_tilted_measure_Ioo_ge_half (ha : Tendsto a l atTop)
    (hprob : ∀ᶠ i in l, IsProbabilityMeasure (ν i))
    {k : ℝ}
    (hint : ∀ᶠ t in 𝓝 k, ∀ᶠ i in l, Integrable (fun x : ℝ => Real.exp ((a i * t) * x)) (ν i))
    (hΛ : ∀ᶠ t in 𝓝 k, Tendsto (fun i => (a i)⁻¹ * cgf id (ν i) (a i * t)) l (𝓝 (Λ t)))
    {x δ : ℝ} (hd : HasDerivAt Λ x k) (hδ : 0 < δ) :
    ∀ᶠ i in l, ENNReal.ofReal (1 / 2) ≤
      (ν i).tilted (fun y : ℝ => (a i * k) * y) (Ioo (x - δ) (x + δ)) := by
  let θ i := (ν i).tilted (fun y : ℝ => (a i * k) * y)
  have hθ : ∀ᶠ i in l, IsProbabilityMeasure (θ i) :=
    (hprob.and hint.self_of_nhds).mono fun i ⟨hp, ht⟩ => by
      have := hp
      exact isProbabilityMeasure_tilted ht
  have htail (t : ℝ) : ∀ᶠ i in l, θ i {y : ℝ | t * x + δ ≤ t * y} ≤
      ENNReal.ofReal (1 / 4) := by
    have hd' : HasDerivAt (fun s : ℝ => Λ (k + s * t)) (x * t) 0 := by
      have harg := ((hasDerivAt_id (0 : ℝ)).mul_const t).const_add k
      simpa only [Function.comp_def, id_eq, one_mul] using hd.comp_of_eq 0 harg (by simp)
    have hslope := hd'.tendsto_slope_zero_right.eventually
      (gt_mem_nhds (lt_add_of_pos_right (x * t) hδ))
    have harg : Tendsto (fun s : ℝ => k + s * t) (𝓝[>] 0) (𝓝 k) := by
      have hc : Continuous (fun s : ℝ => k + s * t) := by fun_prop
      have h := hc.tendsto (0 : ℝ)
      have h' : Tendsto (fun s : ℝ => k + s * t) (𝓝 0) (𝓝 k) := by simpa using h
      exact h'.mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, hslope, hint', hΛ'⟩ :=
      (eventually_mem_nhdsWithin.and (hslope.and (harg.eventually (hint.and hΛ)))).exists
    have hgap : Λ (k + s * t) - Λ k < s * (t * x + δ) := by
      have hdiv : (Λ (k + s * t) - Λ k) / s < x * t + δ := by
        simpa [div_eq_inv_mul] using hslope
      simpa only [mul_comm x t, mul_comm (t * x + δ) s] using (div_lt_iff₀ hs).1 hdiv
    obtain ⟨r, hr, hrs⟩ := exists_between hgap
    have hlim : Tendsto (fun i => (a i)⁻¹ * cgf (fun y : ℝ => (s * t) * y) (θ i) (a i))
        l (𝓝 (Λ (k + s * t) - Λ k)) := by
      refine (hΛ'.sub hΛ.self_of_nhds).congr' ?_
      filter_upwards [hint.self_of_nhds, hint'] with i hk hks
      rw [← mul_sub]
      have he : a i * k + a i * (s * t) = a i * (k + s * t) := by ring
      have hks' : Integrable (fun y : ℝ => Real.exp ((a i * k + a i * (s * t)) * id y))
          (ν i) := by simpa only [he, id_eq] using hks
      have h := cgf_tilted_mul (X := id) (s := a i * (s * t)) hk hks'
      simp only [id_eq, he] at h
      dsimp only [θ]
      congr 1
      simpa only [cgf, mgf, id_eq, mul_assoc] using h.symm
    have hI : ∀ᶠ i in l, Integrable
        (fun y : ℝ => Real.exp (a i * ((s * t) * y))) (θ i) := by
      filter_upwards [hint.self_of_nhds, hint'] with i hk hks
      have hm := integrableExpSet_tilted_mul (X := id) hk
      have hmem : a i * (s * t) ∈ integrableExpSet id (θ i) := by
        change a i * (s * t) ∈ integrableExpSet id
          ((ν i).tilted (fun y : ℝ => (a i * k) * id y))
        rw [hm]
        change Integrable (fun y : ℝ => Real.exp ((a i * k + a i * (s * t)) * y)) (ν i)
        rwa [← mul_add]
      simpa only [integrableExpSet, Set.mem_ofPred_eq, id_eq, mul_assoc] using hmem
    let c := s * (t * x + δ) - r
    have hc : 0 < c := sub_pos.2 hrs
    have hbound := eventually_measure_le_exp_of_le_cgf (μ := θ) (b := c) ha hI
      ((hlim.eventually (gt_mem_nhds hr)).mono fun _ hi => hi.le)
      (S := {y : ℝ | t * x + δ ≤ t * y}) (fun y hy => by
        change c + r ≤ (s * t) * y
        have hy' := mul_le_mul_of_nonneg_left hy hs.le
        dsimp [c]
        linarith [show s * (t * y) = (s * t) * y by ring])
    have hsmall := Real.tendsto_exp_atBot.comp (ha.atTop_mul_const_of_neg (neg_lt_zero.2 hc))
    filter_upwards [hbound, hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
      with i hi hsmall
    exact hi.trans (ENNReal.ofReal_le_ofReal
      (by simpa only [Function.comp_apply, mul_neg] using hsmall.le))
  have hleft : ∀ᶠ i in l, θ i (Iic (x - δ)) ≤ ENNReal.ofReal (1 / 4) := by
    have he : Iic (x - δ) = {y : ℝ | (-1) * x + δ ≤ (-1) * y} := by
      ext y
      simp only [mem_Iic, mem_ofPred_eq, neg_mul, one_mul]
      constructor <;> intro h <;> linarith
    rw [he]
    exact htail (-1)
  have hright : ∀ᶠ i in l, θ i (Ici (x + δ)) ≤ ENNReal.ofReal (1 / 4) := by
    simpa only [one_mul, Ici] using htail 1
  filter_upwards [hθ, hleft, hright] with i hp hl hr
  have := hp
  have hcompl : θ i (Ioo (x - δ) (x + δ))ᶜ ≤ ENNReal.ofReal (1 / 2) := by
    have he : (Ioo (x - δ) (x + δ))ᶜ = Iic (x - δ) ∪ Ici (x + δ) := by
      ext y
      simp only [mem_compl_iff, mem_Ioo, mem_union, mem_Iic, mem_Ici, not_and_or, not_lt]
    rw [he]
    refine (measure_union_le _ _).trans ((add_le_add hl hr).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hadd := prob_add_prob_compl (μ := θ i) (s := Ioo (x - δ) (x + δ))
    isOpen_Ioo.measurableSet
  have hle : (1 : ℝ≥0∞) ≤ θ i (Ioo (x - δ) (x + δ)) + ENNReal.ofReal (1 / 2) :=
    hadd.symm.le.trans (add_le_add_right hcompl _)
  have hhalf : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [hhalf] at hle
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hle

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
  let ε := (b - (k * x - Λ k)) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨r, hr, hrG⟩ := Metric.isOpen_iff.1 hG x hx
  let δ := min r (ε / (|k| + 1))
  have hden : 0 < |k| + 1 := by positivity
  have hδ : 0 < δ := lt_min hr (div_pos hε hden)
  have habs : |k| * δ ≤ ε := by
    have hd' := (le_div_iff₀ hden).1 (min_le_right r (ε / (|k| + 1)))
    nlinarith
  let S := Ioo (x - δ) (x + δ)
  have hSG : S ⊆ G := fun y hy => hrG (by
    change dist y x < r
    rw [Real.dist_eq]
    exact (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩).trans_le (min_le_left _ _))
  let A := k * x + ε
  have hA (y : ℝ) (hy : y ∈ S) : k * y ≤ A := by
    have hy' : |y - x| < δ := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hprod : k * (y - x) ≤ ε := by
      calc
        k * (y - x) ≤ |k * (y - x)| := le_abs_self _
        _ ≤ |k| * δ := by rw [abs_mul]; gcongr
        _ ≤ ε := habs
    dsimp [A]
    linarith
  have hlim : Tendsto (fun i => (a i)⁻¹ * cgf (fun y : ℝ => k * y) (ν i) (a i)) l
      (𝓝 (Λ k)) := by
    simpa only [cgf, mgf, id_eq, mul_assoc] using hΛ.self_of_nhds
  have hbound := eventually_exp_le_measure_of_tilted_ge ha
    (hprob.mono fun _ hp => by have := hp; infer_instance)
    (by simpa only [mul_assoc] using hint.self_of_nhds) hlim isOpen_Ioo.measurableSet hA
    (by norm_num : (0 : ℝ) < 1 / 2)
    (by simpa only [mul_assoc] using eventually_tilted_measure_Ioo_ge_half ha hprob hint hΛ hd hδ)
    (b := b) (by dsimp [A, ε]; linarith)
  exact hbound.mono fun i hi => hi.trans (measure_mono hSG)

/-- The Gärtner–Ellis open-set lower bound when the finite limiting scaled CGF is differentiable
on all of `ℝ`. A quadratic perturbation approximates points of finite rate by derivative
values, including finite-rate boundary points that need not themselves be derivative values. -/
theorem eventually_exp_le_measure_isOpen_of_differentiable_cgf (ha : Tendsto a l atTop)
    (hprob : ∀ᶠ i in l, IsProbabilityMeasure (ν i))
    (hint : ∀ t : ℝ, ∀ᶠ i in l, Integrable (fun x : ℝ => Real.exp ((a i * t) * x)) (ν i))
    (hΛ : ∀ t : ℝ, Tendsto (fun i => (a i)⁻¹ * cgf id (ν i) (a i * t)) l
      (𝓝 (Λ t)))
    (hd : Differentiable ℝ Λ) {G : Set ℝ} (hG : IsOpen G) {x b : ℝ} (hx : x ∈ G)
    (hb : rate x < (b : EReal)) :
    ∀ᶠ i in l, ENNReal.ofReal (Real.exp (-(a i * b))) ≤ ν i G := by
  have hline (t : ℝ) : t * x - Λ t < b :=
    EReal.coe_lt_coe_iff.1 ((le_iSup (fun t => ((t * x - Λ t : ℝ) : EReal)) t).trans_lt hb)
  have hsum : 0 < Λ 0 + b := by linarith [hline 0]
  obtain ⟨δ, hδ, hδG⟩ := Metric.isOpen_iff.1 hG x hx
  let ε := δ ^ 2 / (4 * (Λ 0 + b + 1))
  have hε : 0 < ε := div_pos (sq_pos_of_pos hδ) (by positivity)
  let f : ℝ → ℝ := (Λ - fun t : ℝ => t * x) + fun t : ℝ => ε * t ^ 2
  have hf (t : ℝ) : HasDerivAt f (deriv Λ t - x + ε * (2 * t)) t := by
    simpa only [f, Pi.pow_apply, id_eq, one_mul, mul_one,
      Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (((hd t).hasDerivAt.sub ((hasDerivAt_id t).mul_const x)).add
        (((hasDerivAt_id t).pow 2).const_mul ε))
  let R := 1 + (Λ 0 + b) / ε
  have hfar : ∀ᶠ t in cocompact ℝ ⊓ 𝓟 (univ : Set ℝ), f 0 ≤ f t := by
    have hI : (Icc (-R) R : Set ℝ)ᶜ ∈ cocompact ℝ := isCompact_Icc.compl_mem_cocompact
    have he : ∀ᶠ t in cocompact ℝ, t ∈ (Icc (-R) R : Set ℝ)ᶜ := hI
    refine (he.mono fun t ht => ?_).filter_mono inf_le_left
    have hRt : R < |t| := by
      simpa only [mem_compl_iff, mem_Icc, ← abs_le, not_le] using ht
    have hR1 : 1 ≤ R := le_add_of_nonneg_right (div_nonneg hsum.le hε.le)
    have habs : 1 ≤ |t| := hR1.trans hRt.le
    have hbase : Λ 0 + b ≤ ε * |t| := by
      have : (Λ 0 + b) / ε ≤ |t| := by dsimp [R] at hRt; linarith
      exact by simpa only [mul_comm ε] using (div_le_iff₀ hε).1 this
    have hsq : |t| ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith
    have ht' := hbase.trans (mul_le_mul_of_nonneg_left hsq hε.le)
    simp only [f, Pi.add_apply, Pi.sub_apply, zero_mul, zero_pow (by decide : 2 ≠ 0), sub_zero]
    linarith [hline t]
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  obtain ⟨k, -, hk⟩ := hfc.continuousOn.exists_isMinOn'
    isClosed_univ (mem_univ 0) hfar
  have hmin : f k ≤ f 0 := hk (mem_univ 0)
  have hzero := hk.isLocalMinOn.isLocalMin (by simp : (univ : Set ℝ) ∈ 𝓝 k)
  have hderiv := hzero.hasDerivAt_eq_zero (hf k)
  have hkx : deriv Λ k = x - 2 * ε * k := by linarith
  have hquad : ε * k ^ 2 < Λ 0 + b := by
    simp only [f, Pi.add_apply, Pi.sub_apply, zero_mul, zero_pow (by decide : 2 ≠ 0),
      sub_zero] at hmin
    linarith [hline k]
  have hnear : deriv Λ k ∈ G := hδG (by
    rw [Metric.mem_ball, Real.dist_eq, hkx]
    have heq : 4 * ε * (Λ 0 + b + 1) = δ ^ 2 := by
      dsimp [ε]
      field_simp
    have hlt : (2 * ε * k) ^ 2 < δ ^ 2 := by
      calc
        (2 * ε * k) ^ 2 = 4 * ε * (ε * k ^ 2) := by ring
        _ < 4 * ε * (Λ 0 + b + 1) := by gcongr; linarith
        _ = δ ^ 2 := heq
    have hh := (sq_lt_sq.1 hlt).trans_le (abs_of_pos hδ).le
    rwa [show x - 2 * ε * k - x = -(2 * ε * k) by ring, abs_neg])
  refine eventually_exp_le_measure_isOpen_of_hasDerivAt_cgf ha hprob
    (.of_forall hint) (.of_forall hΛ) (hd k).hasDerivAt hG hnear ?_
  rw [hkx]
  nlinarith [hline k, mul_nonneg hε.le (sq_nonneg k)]

end Real

end ProbabilityTheory
