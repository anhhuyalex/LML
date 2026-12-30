/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.FerromagneticCavity
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SparseBetheFreeEntropy
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SparseFreeEntropy
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Artanh
import TauCeti.Probability.Distributions.Poisson.SizeBias

/-!
# The coupling derivative of the Bethe free entropy along the invariant laws

For a family `ν x` of invariant laws of the cavity recursion at couplings `x > 0` in positive
fields `f ≥ hmin > 0`, the Bethe free entropy `F x = Φ (x, ν x)` has the derivative
`(c / 2) 𝔼 (m m' + tanh x) / (1 + m m' tanh x)` at every `x > 0`: the variation of `ν x` costs
nothing to first order (`abs_sparseBetheFreeEntropy_sub_le_of_transportCost`) and `ν x` is Lipschitz
in `x` in transport distance (`transportCost_le_of_isFixedPt_ferromagnet`).
-/

@[expose] public section

open TauCeti

open MeasureTheory ProbabilityTheory Finset Real Set Filter Topology unitInterval
open scoped NNReal ENNReal

namespace SimpleGraph

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {f : Ω → ℝ}
  {c : ℝ≥0} {hmin : ℝ}

/-- **Invariant laws of the cavity recursion depend on the coupling in a Lipschitz way**, in the
form of the compound law of the incoming fields. -/
theorem transportCost_le_of_isFixedPt_compoundLaw (hmin0 : 0 < hmin) (hf : Measurable f)
    (hh : ∀ ω, hmin ≤ f ω) {J₁ J₂ : ℝ} (hJ₁ : 0 < J₁) (hJ : J₁ ≤ J₂) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : μ (Icc 0 J₂) = 1)
    (hν : ν (Icc 0 J₂) = 1)
    (hμfix : (compoundLaw c ρ f μ).map (fun w => artanh (tanh J₁ * tanh w)) = μ)
    (hνfix : (compoundLaw c ρ f ν).map (fun w => artanh (tanh J₂ * tanh w)) = ν) :
    transportCost (fun z => EDist.edist z.1 z.2) μ ν ≤
      ENNReal.ofReal ((J₂ - J₁) / (artanh (tanh J₁ * tanh hmin) / J₂) ^ 2) := by
  have hm : ∀ J : ℝ, Measurable fun w : ℝ => artanh (tanh J * tanh w) := fun J =>
    measurable_artanh.comp (by fun_prop)
  rw [map_compoundLaw hf (hm J₁)] at hμfix
  rw [map_compoundLaw hf (hm J₂)] at hνfix
  exact transportCost_le_of_isFixedPt_ferromagnet (ρ := (poissonMeasure c).prod ρ)
    (h := fun q => f q.2) (d := Prod.fst) hJ₁ hJ hmin0 (hf.comp measurable_snd)
    (fun q => hh q.2) measurable_fst hμ hν hμfix hνfix

/-- **Stationarity along the family of invariant laws**: for `x` within a factor `2` of `J`, the
free entropy at coupling `x` of the invariant law at `x` and of the invariant law at `J` differ by
`O ((x - J) ^ 2)`. -/
theorem abs_sparseBetheFreeEntropy_family_sub_le (hmin0 : 0 < hmin) (hf : Measurable f)
    (hfi : Integrable f ρ) (hh : ∀ ω, hmin ≤ f ω) {ν : ℝ → Measure ℝ}
    (hprob : ∀ x, 0 < x → IsProbabilityMeasure (ν x))
    (hsupp : ∀ x, 0 < x → ν x (Icc 0 x) = 1)
    (hfix : ∀ x, 0 < x →
      (compoundLaw c ρ f (ν x)).map (fun w => artanh (tanh x * tanh w)) = ν x)
    {J : ℝ} (hJ : 0 < J) {x : ℝ} (hx : x ∈ Ioo (J / 2) (2 * J)) :
    |sparseBetheFreeEntropy c ρ f x (ν x) - sparseBetheFreeEntropy c ρ f x (ν J)| ≤
      ((c : ℝ) ^ 2 / 2 + c / 2 * (tanh (J / 2))⁻¹) *
        (|x - J| / (artanh (tanh (J / 2) * tanh hmin) / (2 * J)) ^ 2) ^ 2 := by
  have hJ2 : 0 < J / 2 := half_pos hJ
  have hx0 : 0 < x := hJ2.trans hx.1
  have := hprob x hx0
  have := hprob J hJ
  set r₀ := artanh (tanh (J / 2) * tanh hmin) / (2 * J) with hr₀
  have hr0 : 0 < r₀ := div_pos (MeasureTheory.artanh_tanh_mul_tanh_pos hJ2 hmin0) (by linarith)
  have hsupp' : ∀ y z, 0 < y → y ≤ z → ν y (Icc 0 z) = 1 := fun y z hy hyz => by
    have := hprob y hy
    exact le_antisymm prob_le_one ((hsupp y hy).symm.le.trans
      (measure_mono (Icc_subset_Icc_right hyz)))
  have hcost : ∀ J₁ J₂ : ℝ, J / 2 ≤ J₁ → J₁ ≤ J₂ → J₂ ≤ 2 * J →
      transportCost (fun z => EDist.edist z.1 z.2) (ν J₁) (ν J₂) ≤
        ENNReal.ofReal ((J₂ - J₁) / r₀ ^ 2) := fun J₁ J₂ h1 h12 h2 => by
    have hJ₁ : 0 < J₁ := hJ2.trans_le h1
    have hJ₂ : 0 < J₂ := hJ₁.trans_le h12
    have := hprob J₁ hJ₁
    have := hprob J₂ hJ₂
    refine (transportCost_le_of_isFixedPt_compoundLaw hmin0 hf hh hJ₁ h12
      (hsupp' J₁ J₂ hJ₁ h12) (hsupp J₂ hJ₂) (hfix J₁ hJ₁) (hfix J₂ hJ₂)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have htm : 0 ≤ tanh hmin := Real.tanh_nonneg_iff.2 hmin0.le
    have hmono : artanh (tanh (J / 2) * tanh hmin) ≤ artanh (tanh J₁ * tanh hmin) := by
      simpa only [mul_comm] using monotone_artanh_mul_tanh htm
        (abs_lt.1 (abs_tanh_lt_one _)).2.le h1
    have hrle : r₀ ≤ artanh (tanh J₁ * tanh hmin) / J₂ :=
      div_le_div₀ (MeasureTheory.artanh_tanh_mul_tanh_pos hJ₁ hmin0).le hmono hJ₂ h2
    exact div_le_div_of_nonneg_left (sub_nonneg.2 h12) (pow_pos hr0 2)
      (pow_le_pow_left₀ hr0.le hrle 2)
  have hW : transportCost (fun z => EDist.edist z.1 z.2) (ν x) (ν J) ≤
      ENNReal.ofReal (|x - J| / r₀ ^ 2) := by
    rcases le_total x J with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub]
      exact hcost x J hx.1.le h (by linarith)
    · rw [abs_of_nonneg (sub_nonneg.2 h), transportCost_comm PseudoEMetricSpace.edist_comm]
      exact hcost J x (by linarith) h hx.2.le
  rw [abs_sub_comm]
  refine (abs_sparseBetheFreeEntropy_sub_le_of_transportCost hf hfi hx0
    (hsupp' x (2 * J) hx0 hx.2.le) (hsupp' J (2 * J) hJ (by linarith)) (hfix x hx0)
    (by positivity) hW).trans ?_
  have htx : tanh (J / 2) ≤ tanh x := Real.tanh_strictMono.monotone hx.1.le
  have htJ2 : 0 < tanh (J / 2) := Real.tanh_pos_iff.2 hJ2
  gcongr

/-- **The coupling derivative of the Bethe free entropy along the invariant laws**: for a family of
invariant laws `ν x` of the cavity recursion at couplings `x > 0` in positive fields, the map
`x ↦ Φ (x, ν x)` has at `J > 0` the derivative `(c / 2) 𝔼 (m m' + tanh J) / (1 + m m' tanh J)`,
`m m' = tanh u tanh u' / tanh J ^ 2`, `u, u' ∼ ν J` i.i.d. -/
theorem hasDerivAt_sparseBetheFreeEntropy_family (hmin0 : 0 < hmin) (hf : Measurable f)
    (hfi : Integrable f ρ) (hh : ∀ ω, hmin ≤ f ω) {ν : ℝ → Measure ℝ}
    (hprob : ∀ x, 0 < x → IsProbabilityMeasure (ν x))
    (hsupp : ∀ x, 0 < x → ν x (Icc 0 x) = 1)
    (hfix : ∀ x, 0 < x →
      (compoundLaw c ρ f (ν x)).map (fun w => artanh (tanh x * tanh w)) = ν x)
    {J : ℝ} (hJ : 0 < J) :
    HasDerivAt (fun x => sparseBetheFreeEntropy c ρ f x (ν x))
      (c / 2 * ∫ z, (tanh z.1 * tanh z.2 / tanh J ^ 2 + tanh J) /
        (1 + tanh z.1 * tanh z.2 / tanh J ^ 2 * tanh J) ∂(ν J).prod (ν J)) J := by
  have := hprob J hJ
  have hν0' : ∀ᵐ u ∂ν J, u ∈ Icc 0 J := (mem_ae_iff_prob_eq_one measurableSet_Icc).2 (hsupp J hJ)
  have hν0 : ∀ᵐ u ∂ν J, 0 ≤ u := hν0'.mono fun u hu => hu.1
  have hL := hasDerivAt_sparseBetheFreeEntropy (c := c) (ρ := ρ) (f := f) hJ hν0
  set K₀ := (c : ℝ) ^ 2 / 2 + c / 2 * (tanh (J / 2))⁻¹ with hK₀
  set r₀ := artanh (tanh (J / 2) * tanh hmin) / (2 * J) with hr₀
  have hR : HasDerivAt (fun x => sparseBetheFreeEntropy c ρ f x (ν x) -
      sparseBetheFreeEntropy c ρ f x (ν J)) 0 J := by
    rw [hasDerivAt_iff_isLittleO]
    have hbig : (fun x => sparseBetheFreeEntropy c ρ f x (ν x) -
        sparseBetheFreeEntropy c ρ f x (ν J) -
          (sparseBetheFreeEntropy c ρ f J (ν J) - sparseBetheFreeEntropy c ρ f J (ν J)) -
        (x - J) • (0 : ℝ)) =O[𝓝 J] fun x => (x - J) ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (K₀ * ((r₀ ^ 2)⁻¹) ^ 2) ?_
      filter_upwards [Ioo_mem_nhds (half_lt_self hJ) (by linarith : J < 2 * J)] with x hx
      have h := abs_sparseBetheFreeEntropy_family_sub_le hmin0 hf hfi hh hprob hsupp hfix hJ hx
      simp only [sub_self, sub_zero, smul_zero, Real.norm_eq_abs, abs_pow, sq_abs]
      refine h.trans_eq ?_
      rw [div_pow, sq_abs]
      ring
    have hlo : (fun x : ℝ => (x - J) ^ 2) =o[𝓝 J] fun x => x - J :=
      (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2)).comp_tendsto
        (tendsto_sub_nhds_zero_iff.2 tendsto_id)
    exact hbig.trans_isLittleO hlo
  have := (hL.add hR).congr_deriv (add_zero _)
  refine this.congr_of_eventuallyEq (.of_forall fun x => ?_)
  rw [Pi.add_apply]
  ring

/-- The integrand of the thermodynamic integration, on a pair of independent incoming fields, is
the one of `hasDerivAt_sparseBetheFreeEntropy` (a product `m m'` of magnetizations being
`tanh u tanh u' / tanh x ^ 2`). -/
theorem integral_pi_fin_two_thermodynamic {x : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∫ z : Fin 2 → ℝ, (tanh (z 0) / tanh x * (tanh (z 1) / tanh x) + tanh x) /
        (1 + tanh (z 0) / tanh x * (tanh (z 1) / tanh x) * tanh x) ∂Measure.pi (fun _ => ν) =
      ∫ z, (tanh z.1 * tanh z.2 / tanh x ^ 2 + tanh x) /
        (1 + tanh z.1 * tanh z.2 / tanh x ^ 2 * tanh x) ∂ν.prod ν := by
  rw [← integral_pi_fin_two_eq_integral_prod ν (fun z : ℝ × ℝ =>
    (tanh z.1 * tanh z.2 / tanh x ^ 2 + tanh x) /
      (1 + tanh z.1 * tanh z.2 / tanh x ^ 2 * tanh x))]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [div_mul_div_comm, ← sq]

/-- **The decoupled limit**: for laws `ν x` of incoming fields in `[0, x]`, the free entropy
`Φ (x, ν x)` converges to `𝔼 log 2 cosh f` as `x ↓ 0`. -/
private theorem tendsto_sparseBetheFreeEntropy_nhdsGT_zero (hf : Measurable f)
    (hfi : Integrable f ρ) {ν : ℝ → Measure ℝ} (hprob : ∀ x, 0 < x → IsProbabilityMeasure (ν x))
    (hsupp : ∀ x, 0 < x → ν x (Icc 0 x) = 1) :
    Tendsto (fun x => sparseBetheFreeEntropy c ρ f x (ν x)) (𝓝[>] 0)
      (𝓝 (∫ ω, Real.log (2 * Real.cosh (f ω)) ∂ρ)) := by
  have h0 : Tendsto (fun x : ℝ => 3 * (c : ℝ) * x) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_const_mul (3 * (c : ℝ))).tendsto 0
    simpa only [mul_zero] using this.mono_left nhdsWithin_le_nhds
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (eventually_nhdsWithin_of_forall fun x hx => ?_) h0)
  have := hprob x hx
  exact abs_sparseBetheFreeEntropy_sub_le_of_support hf hfi hx
    ((mem_ae_iff_prob_eq_one measurableSet_Icc).2 (hsupp x hx))

/-- **The thermodynamic integral is the Bethe free entropy** (Krzakala–Zdeborová, Section 4.3):
for the invariant laws `ν x` of the cavity recursion in positive fields,
`𝔼 log 2 cosh f + ∫₀^J (c / 2) 𝔼 (m m' + tanh x) / (1 + m m' tanh x) dx = Φ (J, ν J)`. -/
theorem integral_thermodynamic_eq_sparseBetheFreeEntropy (hmin0 : 0 < hmin) (hf : Measurable f)
    (hfi : Integrable f ρ) (hh : ∀ ω, hmin ≤ f ω) {ν : ℝ → Measure ℝ}
    (hprob : ∀ x, 0 < x → IsProbabilityMeasure (ν x))
    (hsupp : ∀ x, 0 < x → ν x (Icc 0 x) = 1)
    (hfix : ∀ x, 0 < x →
      (compoundLaw c ρ f (ν x)).map (fun w => artanh (tanh x * tanh w)) = ν x)
    {J : ℝ} (hJ : 0 < J) :
    ∫ ω, Real.log (2 * Real.cosh (f ω)) ∂ρ + ∫ x in (0 : ℝ)..J, (c / 2 : ℝ) *
      ∫ z : Fin 2 → ℝ, (tanh (z 0) / tanh x * (tanh (z 1) / tanh x) + tanh x) /
        (1 + tanh (z 0) / tanh x * (tanh (z 1) / tanh x) * tanh x) ∂Measure.pi (fun _ => ν x) =
      sparseBetheFreeEntropy c ρ f J (ν J) := by
  set F : ℝ → ℝ := fun x => if 0 < x then sparseBetheFreeEntropy c ρ f x (ν x)
    else ∫ ω, Real.log (2 * Real.cosh (f ω)) ∂ρ with hF
  set g : ℝ → ℝ := fun x => (c / 2 : ℝ) *
    ∫ z : Fin 2 → ℝ, (tanh (z 0) / tanh x * (tanh (z 1) / tanh x) + tanh x) /
      (1 + tanh (z 0) / tanh x * (tanh (z 1) / tanh x) * tanh x) ∂Measure.pi (fun _ => ν x)
    with hg
  have hderiv : ∀ x, 0 < x → HasDerivAt F (g x) x := fun x hx => by
    have := hprob x hx
    have h := hasDerivAt_sparseBetheFreeEntropy_family hmin0 hf hfi hh hprob hsupp hfix hx
    rw [← integral_pi_fin_two_thermodynamic (ν x)] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hy' : 0 < y := hy
    simp only [hF, hy', ↓reduceIte]
  have hF0 : F 0 = ∫ ω, Real.log (2 * Real.cosh (f ω)) ∂ρ := by
    simp [hF]
  have hcont : ContinuousOn F (Icc 0 J) := by
    intro x hx
    rcases hx.1.eq_or_lt' with rfl | hx0
    · have h0 : ContinuousWithinAt F (Ioi 0) 0 := by
        rw [ContinuousWithinAt, hF0]
        refine (tendsto_sparseBetheFreeEntropy_nhdsGT_zero (c := c) hf hfi hprob hsupp).congr'
          (eventually_nhdsWithin_of_forall fun y hy => ?_)
        simp only [hF, mem_Ioi.1 hy, ↓reduceIte]
      exact (continuousWithinAt_Ioi_iff_Ici.1 h0).mono Icc_subset_Ici_self
    · exact (hderiv x hx0).continuousAt.continuousWithinAt
  have hnn : ∀ x ∈ Ioo 0 J, 0 ≤ g x := fun x hx => by
    have := hprob x hx.1
    have hxt : 0 < tanh x := Real.tanh_pos_iff.2 hx.1
    have hae := (mem_ae_iff_prob_eq_one measurableSet_Icc).2 (hsupp x hx.1)
    refine mul_nonneg (by positivity) ?_
    rw [integral_pi_fin_two_thermodynamic (ν x)]
    refine integral_nonneg_of_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
      Measure.quasiMeasurePreserving_snd.ae hae] with z hz1 hz2
    have e1 : 0 ≤ tanh z.1 := Real.tanh_nonneg_iff.2 hz1.1
    have e2 : 0 ≤ tanh z.2 := Real.tanh_nonneg_iff.2 hz2.1
    have hm : 0 ≤ tanh z.1 * tanh z.2 / tanh x ^ 2 := by positivity
    exact div_nonneg (by positivity) (by positivity)
  have hint : IntervalIntegrable g volume 0 J :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hJ.le).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont (fun x hx => hderiv x hx.1) hnn)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hJ.le hcont
    (fun x hx => hderiv x hx.1) hint
  rw [hF0] at hftc
  have : F J = sparseBetheFreeEntropy c ρ f J (ν J) := by simp only [hF, hJ, ↓reduceIte]
  linarith

open Classical in
/-- **The free entropy of the sparse Ising ferromagnet is the Bethe free entropy** (Krzakala–
Zdeborová, Section 4.3): for fields `f ≥ hmin > 0`, the mean free energy per vertex of the Ising
model on `G(n, p n)`, `n p n → c`, converges to `Φ (J, ν)`, `ν` the invariant law of the incoming
fields on `[0, J]`. -/
theorem tendsto_integral_integral_log_sum_exp_binomialRandom_eq_sparseBetheFreeEntropy
    (hf : Measurable f) (hfi : Integrable f ρ) (hmin0 : 0 < hmin) (hh : ∀ ω, hmin ≤ f ω) {J : ℝ}
    (hJ : 0 < J) {c : ℝ≥0} {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hνI : ν (Icc 0 J) = 1)
    (hfix : (compoundLaw c ρ f ν).map (fun w => artanh (tanh J * tanh w)) = ν) :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ * ∫ G : SimpleGraph (Fin (n + 1)),
        ∫ ω : Fin (n + 1) → Ω, Real.log (∑ x, Real.exp
          (G.isingEnergy (fun w => f (ω w)) (fun _ => J) x)) ∂(Measure.pi fun _ => ρ)
          ∂G(Fin (n + 1), p (n + 1))) atTop
      (𝓝 (sparseBetheFreeEntropy c ρ f J ν)) := by
  have hm : ∀ x : ℝ, Measurable fun w : ℝ => artanh (tanh x * tanh w) := fun x =>
    measurable_artanh.comp (by fun_prop)
  choose! νf hprob hIν hfixd hconv using fun x (hx : 0 < x) =>
    exists_isFixedPt_tendsto_iterate_of_pos (ρ := ρ) hf hmin0 hh hx c
  have hfixc : ∀ x, 0 < x →
      (compoundLaw c ρ f (νf x)).map (fun w => artanh (tanh x * tanh w)) = νf x :=
    fun x hx => (map_compoundLaw hf (hm x) (νf x)).trans (hfixd x hx)
  have hνJ : ν = νf J := by
    set ρ' := (poissonMeasure c).prod ρ with hρ'
    have hfm : Measurable fun q : ℕ × Ω => f q.2 := hf.comp measurable_snd
    have hd : ∫⁻ q : ℕ × Ω, (q.1 : ℝ≥0∞) ∂ρ' ≠ ∞ := by
      rw [hρ', lintegral_prod _ (by fun_prop)]
      simp [TauCeti.Probability.lintegral_natCast_poissonMeasure]
    have hu := existsUnique_isFixedPt_ferromagnet (ρ := ρ') (h := fun q => f q.2) (d := Prod.fst)
      hJ hmin0 hfm (fun q => hh q.2) measurable_fst hd
    have := hprob J hJ
    have hfix' : 𝒯[c, ρ, f, J] ν = ν :=
      ((map_compoundLaw hf (hm J) ν).symm.trans hfix)
    exact hu.unique ⟨⟨inferInstance, hνI⟩, hfix'⟩ ⟨⟨hprob J hJ, hIν J hJ⟩, hfixd J hJ⟩
  have hlim := tendsto_integral_integral_log_sum_exp_binomialRandom hf hfi
    (fun ω => hmin0.le.trans (hh ω)) hJ hp (ν := νf) hprob hIν hconv
  rw [integral_thermodynamic_eq_sparseBetheFreeEntropy hmin0 hf hfi hh hprob hIν hfixc hJ,
    ← hνJ] at hlim
  exact hlim

end SimpleGraph
