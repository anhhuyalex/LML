/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.Semigroups.Generator.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Probability.Process.TimeAverage

/-!
# The martingale of a Markov semigroup and its generator

Let `S` be a strongly continuous semigroup with generator `A`, acting on a Banach space `V` of
observables of a process `(X t)`. If `(X t)` is a Markov process with semigroup `S`, then
`f (X t) - ∫ s in 0..t, A f (X s)` is a martingale for every `f` in the domain of `A`.

The space `V` is abstract. The process enters through the continuous linear maps `J t : V → L¹(P)`,
which send an observable `f` to the random variable `f (X t)`. The Markov property says that the
conditional expectation of `J t f` at time `s` is `J s (S (t - s) f)`. This covers the space
`C₀(E)` for a Feller process as well as `Lᵖ(μ)` for a stationary process with law `μ`.

## Main results

* `TauCeti.Semigroups.StronglyContinuousSemigroup.sub_eq_integral_generator`: the orbit of a vector
  in the domain is the integral of the orbit of its image under the generator.
* `ProbabilityTheory.martingale_sub_integral_generator`: the martingale.
* `ProbabilityTheory.martingale_comp_sub_integral_generator_of_measurePreserving`: the case of a
  stationary process and a semigroup on `Lᵖ(μ)`, `p ≥ 1`.
* `ProbabilityTheory.martingale_comp_sub_integral_generator_zeroAtInfty`: the case of a Feller
  process and a semigroup on `C₀(E)`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 2.6(d).
-/

public section

open MeasureTheory Set Filter TauCeti.Semigroups
open scoped ENNReal NNReal Topology ZeroAtInfty

/-- For a continuous linear functional `φ` and a vector `x` in the domain of the generator `A`, we
have `φ (S t x - x) = ∫ s in 0..t, φ (S s (A x))`. -/
theorem TauCeti.Semigroups.StronglyContinuousSemigroup.sub_eq_integral_generator {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (S : StronglyContinuousSemigroup V)
    (x : S.generator.domain) (φ : V →L[ℝ] F) {t : ℝ} (ht : 0 ≤ t) :
    φ (S.realOperator t x - x) = ∫ s in (0 : ℝ)..t, φ (S.realOperator s (S.generator x)) := by
  have hx : (x : V) ∈ S.domain := by
    rw [← S.generator_domain]
    exact x.property
  have hint : IntervalIntegrable (fun s : ℝ => S.realOperator s (S.generator x)) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact (S.realOperator_continuousOn_Ici _).mono fun _ hs => hs.1
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    ((S.realOperator_continuousOn_Ici x).mono Icc_subset_Ici_self)
    (fun s hs => (S.realOperator_hasDerivWithinAt_map_generator ⟨x, hx⟩ hs.1.le).mono
      Ioi_subset_Ici_self) hint
  rw [φ.intervalIntegral_comp_comm hint, h, S.realOperator_zero_apply]

namespace ProbabilityTheory

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A progressive process that is bounded in `L¹` is integrable on every finite time interval. -/
private lemma integrable_uncurry_of_integral_norm_le {Z : ℝ≥0 → Ω → ℝ} {C : ℝ}
    (hZ : IsStronglyProgressive ℱ Z) (hi : ∀ t, Integrable (Z t) P)
    (hC : ∀ t, ∫ ω, ‖Z t ω‖ ∂P ≤ C) (T : ℝ≥0) :
    Integrable (Function.uncurry fun (u : ℝ) ω => Z u.toNNReal ω)
      ((volume.restrict (Ioc 0 (T : ℝ))).prod P) := by
  have hm : StronglyMeasurable fun p : ℝ × Ω => Z (min p.1.toNNReal T) p.2 := by
    have h : StronglyMeasurable[MeasurableSpace.prod inferInstance (ℱ T)]
        (fun p : ℝ × Ω ↦ Z (min p.1.toNNReal T) p.2) :=
      (hZ T).comp_measurable
        (((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
          (h := fun _ ↦ min_le_right _ _) |>.prodMk measurable_snd)
    exact h.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (ℱ.le T)))
  have hae : (Function.uncurry fun (u : ℝ) ω => Z u.toNNReal ω) =ᵐ[(volume.restrict
      (Ioc 0 (T : ℝ))).prod P] fun p : ℝ × Ω => Z (min p.1.toNNReal T) p.2 := by
    have h : ∀ᵐ p ∂(volume.restrict (Ioc 0 (T : ℝ))).prod P, p.1 ∈ Ioc 0 (T : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h] with p hp
    have : p.1.toNNReal ≤ T := by simpa using Real.toNNReal_le_toNNReal hp.2
    simp [Function.uncurry, min_eq_left this]
  refine (integrable_prod_iff (hm.aestronglyMeasurable.congr hae.symm)).2
    ⟨.of_forall fun u => hi u.toNNReal, ?_⟩
  refine .of_bound (C := C) ?_ (.of_forall fun u => ?_)
  · exact ((hm.aestronglyMeasurable.congr hae.symm).norm).integral_prod_right'
  · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hC u.toNNReal

/-- The increment of the integral of a time integral over a set `A`, by Fubini's theorem. -/
private lemma setIntegral_timeIntegral_sub {Z : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
    (hprod : Integrable (Function.uncurry fun (u : ℝ) ω => Z u.toNNReal ω)
      ((volume.restrict (Ioc 0 (t : ℝ))).prod P)) (hst : s ≤ t)
    (ht : Integrable (fun ω => ∫ u in (0 : ℝ)..t, Z u.toNNReal ω) P)
    (hs : Integrable (fun ω => ∫ u in (0 : ℝ)..s, Z u.toNNReal ω) P) (A : Set Ω) :
    ∫ ω in A, (∫ u in (0 : ℝ)..t, Z u.toNNReal ω) ∂P -
      ∫ ω in A, (∫ u in (0 : ℝ)..s, Z u.toNNReal ω) ∂P =
      ∫ u in (s : ℝ)..t, ∫ ω in A, Z u.toNNReal ω ∂P := by
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have hsub : Ioc (s : ℝ) t ⊆ Ioc 0 (t : ℝ) := Ioc_subset_Ioc_left s.coe_nonneg
  rw [← integral_sub ht.integrableOn hs.integrableOn, intervalIntegral_integral_swap]
  · refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hprod.prod_left_ae] with ω hω
    have h0t : IntervalIntegrable (fun u : ℝ => Z u.toNNReal ω) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).2 hω
    exact intervalIntegral.integral_interval_sub_left h0t (h0t.mono_set (by
      rw [uIcc_of_le s.coe_nonneg, uIcc_of_le t.coe_nonneg]
      exact Icc_subset_Icc_right hst'))
  · rw [uIoc_of_le hst']
    exact hprod.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl)
      Measure.restrict_le_self)

/-- **The martingale of a Markov semigroup.** Let `S` be a strongly continuous semigroup on a space
`V` of observables with generator `A`, and let `J t : V → L¹(P)` be the evaluation of an observable
at time `t`. Suppose that the maps `J t` are uniformly bounded and have the Markov property
`𝔼[J t f | ℱ s] = J s (S (t - s) f)`. Then `J t f - ∫ s in 0..t, J s (A f)` is a martingale for `f`
in the domain of `A`. The processes `U` and `Z` are versions of `J t f` and `J t (A f)` for which
the time integral is defined path by path. -/
theorem martingale_sub_integral_generator [CompleteSpace V] {S : StronglyContinuousSemigroup V}
    {J : ℝ≥0 → V →L[ℝ] Lp ℝ 1 P} {C : ℝ} (hJ : ∀ t, ‖J t‖ ≤ C)
    (hM : ∀ s t, s ≤ t → ∀ f, P[J t f | ℱ s] =ᵐ[P] J s (S (t - s) f))
    (f : S.generator.domain) {U Z : ℝ≥0 → Ω → ℝ} (hU : StronglyAdapted ℱ U)
    (hUJ : ∀ t, U t =ᵐ[P] J t f) (hZ : IsStronglyProgressive ℱ Z)
    (hZJ : ∀ t, Z t =ᵐ[P] J t (S.generator f)) :
    Martingale (fun t ω => U t ω - ∫ s in (0 : ℝ)..t, Z s.toNNReal ω) ℱ P := by
  have hJi (t : ℝ≥0) (g : V) : Integrable (J t g) P := L1.integrable_coeFn _
  have hUi (t : ℝ≥0) : Integrable (U t) P := (hJi t f).congr (hUJ t).symm
  have hZi (t : ℝ≥0) : Integrable (Z t) P := (hJi t _).congr (hZJ t).symm
  have hZC (t : ℝ≥0) : ∫ ω, ‖Z t ω‖ ∂P ≤ C * ‖S.generator f‖ := by
    have h : ∫ ω, ‖Z t ω‖ ∂P = ‖J t (S.generator f)‖ := by
      rw [L1.norm_eq_integral_norm]
      exact integral_congr_ae ((hZJ t).fun_comp (‖·‖))
    exact h.trans_le <| (J t).le_of_opNorm_le (hJ t) _
  have hprod := integrable_uncurry_of_integral_norm_le hZ hZi hZC
  have hIi (t : ℝ≥0) : Integrable (fun ω => ∫ s in (0 : ℝ)..t, Z s.toNNReal ω) P := by
    simp only [intervalIntegral.integral_of_le t.coe_nonneg]
    exact (hprod t).integral_prod_right
  have hMi (t : ℝ≥0) := (hUi t).sub (hIi t)
  have hadapt := hU.sub hZ.stronglyAdapted_timeIntegral
  refine ⟨hadapt, @fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hMi t)
    (fun _ _ _ => (hMi s).integrableOn) (fun A hA _ => ?_) (hadapt s).aestronglyMeasurable).symm
  let φ : Lp ℝ 1 P →L[ℝ] ℝ := (L1.integralCLM (E := ℝ)).comp (LpToLpRestrictCLM Ω ℝ ℝ P 1 A)
  have hφ (g : Lp ℝ 1 P) : φ g = ∫ ω in A, g ω ∂P :=
    (L1.integral_eq _).symm.trans <| (L1.integral_eq_integral _).trans
      (integral_congr_ae (LpToLpRestrictCLM_coeFn ℝ A g))
  have hset (u : ℝ≥0) (hsu : s ≤ u) (g : V) : ∫ ω in A, J u g ω ∂P = φ (J s (S (u - s) g)) := by
    rw [hφ, ← setIntegral_condExp (ℱ.le s) (hJi u g) hA]
    exact integral_congr_ae (ae_restrict_of_ae (hM s u hsu g))
  have h1 : ∫ ω in A, U t ω ∂P - ∫ ω in A, U s ω ∂P =
      ∫ r in (0 : ℝ)..(t - s : ℝ≥0), φ (J s (S.realOperator r (S.generator f))) := by
    have hUA (u : ℝ≥0) : ∫ ω in A, U u ω ∂P = ∫ ω in A, J u f ω ∂P :=
      integral_congr_ae (ae_restrict_of_ae (hUJ u))
    rw [hUA, hUA, hset t hst, ← hφ (J s f)]
    simpa only [ContinuousLinearMap.comp_apply, S.realOperator_coe, map_sub] using
      S.sub_eq_integral_generator f (φ.comp (J s)) (t - s).coe_nonneg
  have h2 : ∫ ω in A, (∫ u in (0 : ℝ)..t, Z u.toNNReal ω) ∂P -
      ∫ ω in A, (∫ u in (0 : ℝ)..s, Z u.toNNReal ω) ∂P =
      ∫ r in (0 : ℝ)..(t - s : ℝ≥0), φ (J s (S.realOperator r (S.generator f))) := by
    have hst' : ((t - s : ℝ≥0) : ℝ) = t - s := NNReal.coe_sub hst
    rw [setIntegral_timeIntegral_sub (hprod t) hst (hIi t) (hIi s) A, hst', ← sub_self (s : ℝ),
      ← intervalIntegral.integral_comp_sub_right
        (fun r => φ (J s (S.realOperator r (S.generator f)))) (s : ℝ)]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (NNReal.coe_le_coe.2 hst)] at hu
    have hsu : s ≤ u.toNNReal := NNReal.le_toNNReal_of_coe_le hu.1
    have hus : u.toNNReal - s = (u - s).toNNReal := by
      rw [NNReal.sub_def, Real.coe_toNNReal _ (s.coe_nonneg.trans hu.1)]
    rw [integral_congr_ae (ae_restrict_of_ae (hZJ _)), hset _ hsu, S.realOperator_def, hus]
  simp only [Pi.sub_apply]
  rw [integral_sub (hUi s).integrableOn (hIi s).integrableOn,
    integral_sub (hUi t).integrableOn (hIi t).integrableOn]
  linarith

omit [IsFiniteMeasure P] in
/-- A map `e` from observables to random variables that is linear almost everywhere and bounded in
`L¹` is given by a continuous linear map into `L¹(P)`. -/
private lemma exists_continuousLinearMap_ae_eq {e : V → Ω → ℝ} {C : ℝ}
    (hi : ∀ f, Integrable (e f) P) (hadd : ∀ f g, e (f + g) =ᵐ[P] e f + e g)
    (hsmul : ∀ (c : ℝ) f, e (c • f) =ᵐ[P] c • e f) (hC : ∀ f, ∫ ω, ‖e f ω‖ ∂P ≤ C * ‖f‖)
    (hC0 : 0 ≤ C) : ∃ J : V →L[ℝ] Lp ℝ 1 P, ‖J‖ ≤ C ∧ ∀ f, e f =ᵐ[P] J f := by
  refine ⟨LinearMap.mkContinuous
    { toFun f := (hi f).toL1
      map_add' f g := by
        rw [← Integrable.toL1_add]
        exact (Integrable.toL1_eq_toL1_iff _ _ _ _).2 (hadd f g)
      map_smul' c f := by
        rw [RingHom.id_apply, ← Integrable.toL1_smul]
        exact (Integrable.toL1_eq_toL1_iff _ _ _ _).2 (hsmul c f) } C fun f => ?_,
    LinearMap.mkContinuous_norm_le _ hC0 _, fun f => (hi f).coeFn_toL1.symm⟩
  refine le_of_eq_of_le ?_ (hC f)
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae ((hi f).coeFn_toL1.fun_comp (‖·‖))

/-- **The martingale of a stationary Markov process.** Let `X` be a stationary process with law `μ`
at every time and with the Markov property for the semigroup `S` on `Lᵖ(μ)`. Then
`f (X t) - ∫ s in 0..t, A f (X s)` is a martingale for every `f` in the domain of the generator `A`
of `S`. -/
theorem martingale_comp_sub_integral_generator_of_measurePreserving {E : Type*} [MeasurableSpace E]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] {μ : Measure E} {X : ℝ≥0 → Ω → E} (hX : IsProgressive ℱ X)
    (hXμ : ∀ t, MeasurePreserving (X t) P μ) {S : StronglyContinuousSemigroup (Lp ℝ p μ)}
    (hM : ∀ s t, s ≤ t → ∀ f : Lp ℝ p μ,
      P[fun ω => f (X t ω) | ℱ s] =ᵐ[P] fun ω => S (t - s) f (X s ω))
    (f : S.generator.domain) :
    Martingale (fun t ω => (f : Lp ℝ p μ) (X t ω) -
      ∫ s in (0 : ℝ)..t, S.generator f (X s.toNNReal ω)) ℱ P := by
  have hL (t : ℝ≥0) (g : Lp ℝ p μ) : MemLp (fun ω => g (X t ω)) p P :=
    (Lp.memLp g).comp_measurePreserving (hXμ t)
  have hex (t : ℝ≥0) := exists_continuousLinearMap_ae_eq (P := P)
    (e := fun (g : Lp ℝ p μ) ω => g (X t ω))
    (C := (P univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal)
    (fun g => (hL t g).integrable hp.out)
    (fun g h => (hXμ t).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add g h))
    (fun c g => (hXμ t).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c g))
    (fun g => by
      have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp.out (hL t g).aestronglyMeasurable
      have h2 : eLpNorm (fun ω => g (X t ω)) p P = eLpNorm g p μ :=
        eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable g) (hXμ t)
      have h3 : ∫ ω, ‖g (X t ω)‖ ∂P = (eLpNorm (fun ω => g (X t ω)) 1 P).toReal := by
        rw [integral_norm_eq_lintegral_eNorm (hL t g).aestronglyMeasurable,
          eLpNorm_one_eq_lintegral_eNorm (hL t g).aestronglyMeasurable]
      refine h3.trans_le ?_
      rw [mul_comm, Lp.norm_def, ← ENNReal.toReal_mul, ← h2]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top (hL t g).eLpNorm_ne_top ?_) h1
      refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
      rw [ENNReal.toReal_one, div_one, sub_nonneg]
      rcases eq_or_ne p ∞ with rfl | hp'
      · simp
      · exact div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hp' hp.out)
          ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  choose J hJ hJe using hex
  have hprog (g : Lp ℝ p μ) : IsStronglyProgressive ℱ fun t ω => g (X t ω) := fun t =>
    (Lp.stronglyMeasurable g).comp_measurable (hX t)
  refine martingale_sub_integral_generator hJ (fun s t hst g => ?_) f (hprog f).stronglyAdapted
    (fun t => hJe t f) (hprog _) fun t => hJe t _
  exact (condExp_congr_ae (hJe t g).symm).trans ((hM s t hst g).trans (hJe s _))

/-- **The martingale of a Feller process.** Let `X` be a process with the Markov property for the
semigroup `S` on the space of continuous functions that vanish at infinity. Then
`f (X t) - ∫ s in 0..t, A f (X s)` is a martingale for every `f` in the domain of the generator `A`
of `S`. -/
theorem martingale_comp_sub_integral_generator_zeroAtInfty {E : Type*} [TopologicalSpace E]
    {X : ℝ≥0 → Ω → E} (hX : IsStronglyProgressive ℱ X)
    {S : StronglyContinuousSemigroup C₀(E, ℝ)}
    (hM : ∀ s t, s ≤ t → ∀ f : C₀(E, ℝ),
      P[fun ω => f (X t ω) | ℱ s] =ᵐ[P] fun ω => S (t - s) f (X s ω))
    (f : S.generator.domain) :
    Martingale (fun t ω => (f : C₀(E, ℝ)) (X t ω) -
      ∫ s in (0 : ℝ)..t, S.generator f (X s.toNNReal ω)) ℱ P := by
  have hprog (g : C₀(E, ℝ)) : IsStronglyProgressive ℱ fun t ω => g (X t ω) := fun t =>
    g.continuous.comp_stronglyMeasurable (hX t)
  have hle (g : C₀(E, ℝ)) (x : E) : ‖g x‖ ≤ ‖g‖ := g.toBCF.norm_coe_le_norm x
  have hi (t : ℝ≥0) (g : C₀(E, ℝ)) : Integrable (fun ω => g (X t ω)) P :=
    .of_bound (((hprog g).stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable ‖g‖
      (.of_forall fun ω => hle g _)
  have hex (t : ℝ≥0) := exists_continuousLinearMap_ae_eq (P := P)
    (e := fun (g : C₀(E, ℝ)) ω => g (X t ω)) (C := P.real univ) (hi t)
    (fun g h => .rfl) (fun c g => .rfl) (fun g => by
      refine (integral_mono (hi t g).norm (integrable_const ‖g‖) fun ω => hle g _).trans_eq ?_
      simp) measureReal_nonneg
  choose J hJ hJe using hex
  refine martingale_sub_integral_generator hJ (fun s t hst g => ?_) f (hprog f).stronglyAdapted
    (fun t => hJe t f) (hprog _) fun t => hJe t _
  exact (condExp_congr_ae (hJe t g).symm).trans ((hM s t hst g).trans (hJe s _))

end ProbabilityTheory
