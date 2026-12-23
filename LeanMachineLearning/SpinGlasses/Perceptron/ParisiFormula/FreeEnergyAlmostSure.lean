/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.CountableMajorants
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CapacityUpperBound
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawUniversality
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PressureDifferentiability
public import TauCeti.MeasureTheory.Integral.Pi
public import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
public import TauCeti.Probability.Concentration.SubgaussianTail

/-!
# Almost sure convergence of the perceptron free energy for all activation functions at once

Let the patterns with index `N` be `M N` independent vectors with a law `ν N` on `ℝ^N`, for all `N`
on one probability space and with any dependence between different `N`. If `M N / N → α` and the
mean free energy per spin converges to the variational value `𝒫 g α` for every bounded continuous
`g`, then, on one event of probability one, the free energy per spin itself converges to `𝒫 g α` for
every bounded continuous `g`.

For one function this is the concentration of the free energy and the Borel–Cantelli lemma. The
exceptional event does not depend on the function, since the free energy is nondecreasing in the
activation function and countably many functions suffice for monotone functionals
(`BoundedContinuousFunction.exists_countable_forall_tendsto_of_monotone`).

## Main results

* `SpinGlasses.ae_tendsto_perceptronFreeEnergy`: almost sure convergence for one function.
* `SpinGlasses.ae_forall_tendsto_perceptronFreeEnergy`: convergence for all bounded continuous
  functions on one event.
* `SpinGlasses.ae_eventually_perceptronFreeEnergy_le`: a bound of the free energy of order `M` for
  activation functions with an exponential moment.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 2.3.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction Set
open scoped NNReal ENNReal

namespace SpinGlasses

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ → ℕ} {α K : ℝ} {f : ℝ → ℝ}
  {ν : ∀ N, Measure (Fin N → ℝ)} [∀ N, IsProbabilityMeasure (ν N)]
  {X : ∀ N, Ω → Fin (M N) → Fin N → ℝ}

/-- **The free energy per spin converges almost surely** if its mean converges, for a bounded
activation function and independent patterns with any law. The patterns for different `N` may have
any joint law. -/
theorem ae_tendsto_perceptronFreeEnergy (hX : ∀ N, HasLaw (X N) (Measure.pi fun _ => ν N) P)
    (hf : Measurable f) (hK : ∀ y, |f y| ≤ K)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {L : ℝ}
    (hlim : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x
      ∂(Measure.pi fun _ : Fin (M N) => ν N)) atTop (𝓝 L)) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * perceptronFreeEnergy f (X N ω)) atTop (𝓝 L) := by
  have hprob : IsProbabilityMeasure P := (hX 0).isProbabilityMeasure_iff.2 inferInstance
  have hα : 0 ≤ α := ge_of_tendsto' hM fun N => by positivity
  -- one bound for the variance proxies
  let v : ℝ≥0 := ⟨(α + 1) * (K ^ 2 + 1), by positivity⟩
  have hv : 0 < (v : ℝ) := by change 0 < (α + 1) * (K ^ 2 + 1); positivity
  have hkey (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      ω ∉ {ω | N * δ ≤ |perceptronFreeEnergy f (X N ω) - N * L|} := by
    refine TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measureReal_le
      (b := fun N : ℕ => 2 * Real.exp (N * -(δ ^ 2 / (8 * v)))) ((Real.summable_exp_nat_mul_iff.2
        (neg_neg_of_pos (by positivity))).mul_left 2) ?_
    filter_upwards [hM.eventually_le_const (lt_add_one α), eventually_gt_atTop 0,
      (tendsto_iff_dist_tendsto_zero.1 hlim).eventually_le_const (half_pos hδ)] with N hN hN0 hd
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
    have hMv : (M N : ℝ) * K ^ 2 ≤ (N * v : ℝ≥0) := by
      rw [div_le_iff₀ hN'] at hN
      push_cast
      change (M N : ℝ) * K ^ 2 ≤ N * ((α + 1) * (K ^ 2 + 1))
      nlinarith [sq_nonneg K]
    have h := TauCeti.Probability.measureReal_abs_sub_ge_le_of_hasSubgaussianMGF
      (hasSubgaussianMGF_perceptronFreeEnergy_sub_integral (M N) (ν N) hf hK hMv)
      (t := N * L) (ε := N * δ) (by
        rw [Real.dist_eq, ← mul_le_mul_iff_right₀ hN', ← abs_of_pos hN', ← abs_mul,
          abs_of_pos hN', mul_sub, mul_inv_cancel_left₀ hN'.ne'] at hd
        exact hd.trans_eq (by ring))
    rw [← (hX N).map_eq, map_measureReal_apply_of_aemeasurable (hX N).aemeasurable
      (measurableSet_le measurable_const (by
        have := measurable_perceptronFreeEnergy (M := M N) (N := N) hf
        fun_prop))] at h
    refine h.trans_eq ?_
    push_cast
    congr 2
    field_simp
    ring
  filter_upwards [ae_all_iff.2 fun n : ℕ => hkey (n + 1 : ℝ)⁻¹ (by positivity)] with ω hω
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  filter_upwards [hω n, eventually_gt_atTop 0] with N hN hN0
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  rw [one_div] at hn
  rw [Real.dist_eq, ← mul_lt_mul_iff_right₀ hN', ← abs_of_pos hN', ← abs_mul, abs_of_pos hN',
    mul_sub, mul_inv_cancel_left₀ hN'.ne']
  exact (not_le.1 hN).trans (mul_lt_mul_of_pos_left hn hN')

/-- **The free energy per spin converges for all bounded continuous activation functions on one
event of probability one,** if its mean converges to the variational value for each of them. -/
theorem ae_forall_tendsto_perceptronFreeEnergy
    (hX : ∀ N, HasLaw (X N) (Measure.pi fun _ => ν N) P)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hlim : ∀ g : ℝ →ᵇ ℝ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy g x
      ∂(Measure.pi fun _ : Fin (M N) => ν N)) atTop (𝓝 (perceptronParisiValue g α))) :
    ∀ᵐ ω ∂P, ∀ g : ℝ →ᵇ ℝ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * perceptronFreeEnergy g (X N ω)) atTop
      (𝓝 (perceptronParisiValue g α)) := by
  have hα : 0 ≤ α := ge_of_tendsto' hM fun N => by positivity
  obtain ⟨S, hS, h⟩ := exists_countable_forall_tendsto_of_monotone (X := ℝ) (atTop : Filter ℕ)
  have hae : ∀ᵐ ω ∂P, ∀ v ∈ S, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * perceptronFreeEnergy v (X N ω))
      atTop (𝓝 (perceptronParisiValue v α)) := (ae_ball_iff hS).2 fun v _ =>
    ae_tendsto_perceptronFreeEnergy hX v.continuous.measurable v.norm_coe_le_norm hM (hlim v)
  filter_upwards [hae] with ω hω
  refine h (fun N g => (N : ℝ)⁻¹ * perceptronFreeEnergy g (X N ω))
    (fun g => perceptronParisiValue g α)
    (fun N _ _ h => mul_le_mul_of_nonneg_left (perceptronFreeEnergy_mono (X N ω) h)
      (by positivity))
    (fun g v C hv hg => ?_) hω
  refine tendsto_perceptronParisiValue (C := C)
    ⟨g.continuous.measurable, isBigO_one_add_abs_of_forall_abs_le g.norm_coe_le_norm⟩
    (fun n => (v n).continuous.measurable) (fun n x => (hv n x).trans ?_) hα (ae_of_all _ hg)
  exact le_mul_of_one_le_right ((abs_nonneg _).trans (hv n x)) (by simp)

/-! ### An upper bound of linear order for unbounded activation functions -/

/-- **The exponential moment of the free energy:** if the exponential moment of the activation
function at the field of one pattern is at most `C` for every spin configuration, then the
exponential of the free energy of `M` independent patterns has a mean of at most `C ^ M`. -/
theorem lintegral_exp_perceptronFreeEnergy_le {N : ℕ} (M : ℕ) (ν : Measure (Fin N → ℝ))
    [IsProbabilityMeasure ν] (hf : Measurable f) {C : ℝ≥0∞}
    (hC : ∀ σ : Fin N → ℤˣ, ∫⁻ y, ENNReal.ofReal (Real.exp (f patternField[N, σ, y])) ∂ν ≤ C) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (perceptronFreeEnergy f x)) ∂(Measure.pi fun _ : Fin M => ν) ≤
      C ^ M := by
  have hm (σ : Fin N → ℤˣ) : Measurable fun y => ENNReal.ofReal (Real.exp
      (f patternField[N, σ, y])) :=
    (Real.measurable_exp.comp (hf.comp (by fun_prop))).ennreal_ofReal
  have he (x : Fin M → Fin N → ℝ) : ENNReal.ofReal (Real.exp (perceptronFreeEnergy f x)) =
      ∫⁻ σ, ∏ a, ENNReal.ofReal (Real.exp (f patternField[N, σ, x a]))
        ∂uniformOn (univ : Set (Fin N → ℤˣ)) := by
    rw [perceptronFreeEnergy_eq_log_integral_uniformOn, Real.exp_log (integral_exp_pos .of_finite),
      ofReal_integral_eq_lintegral_ofReal .of_finite (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    simp only [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  simp only [he]
  rw [lintegral_lintegral_swap (measurable_from_prod_countable_left fun σ =>
    Finset.measurable_prod _ fun a _ => (hm σ).comp (measurable_pi_apply a)).aemeasurable]
  refine (lintegral_mono (g := fun _ => C ^ M) fun σ => ?_).trans_eq (by simp)
  rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin M => ν) fun _ => hm σ]
  exact (Finset.prod_le_prod fun _ _ => hC σ).trans_eq (by simp)

/-- **Almost surely the free energy is eventually at most `(c + 1) M`,** if the exponential moment
of the activation function at the field of one pattern is at most `exp c`, uniformly in `N` and in
the spin configuration. The activation function need not be bounded. -/
theorem ae_eventually_perceptronFreeEnergy_le (hX : ∀ N, HasLaw (X N) (Measure.pi fun _ => ν N) P)
    (hf : Measurable f) (hα : 0 < α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    {c : ℝ} (hc : ∀ᶠ N in atTop, ∀ σ : Fin N → ℤˣ,
      ∫⁻ y, ENNReal.ofReal (Real.exp (f patternField[N, σ, y])) ∂ν N ≤
        ENNReal.ofReal (Real.exp c)) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop, perceptronFreeEnergy f (X N ω) ≤ (c + 1) * M N := by
  have hprob : IsProbabilityMeasure P := (hX 0).isProbabilityMeasure_iff.2 inferInstance
  have h := TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measureReal_le (ν := P)
    (s := fun N => {ω | (c + 1) * M N ≤ perceptronFreeEnergy f (X N ω)})
    (b := fun N : ℕ => Real.exp (N * -(α / 2)))
    (Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos (by positivity))) ?_
  · exact h.mono fun ω hω => hω.mono fun N hN => (not_le.1 hN).le
  filter_upwards [hc, hM.eventually_const_le (half_lt_self hα), eventually_gt_atTop 0]
    with N hN hMN hN0
  rw [le_div_iff₀ (Nat.cast_pos.2 hN0)] at hMN
  have hF := measurable_perceptronFreeEnergy (M := M N) (N := N) hf
  have hs : MeasurableSet {x : Fin (M N) → Fin N → ℝ | (c + 1) * M N ≤ perceptronFreeEnergy f x} :=
    measurableSet_le measurable_const hF
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ?_
  calc P (X N ⁻¹' {x | (c + 1) * M N ≤ perceptronFreeEnergy f x})
      = (Measure.pi fun _ : Fin (M N) => ν N) {x | (c + 1) * M N ≤ perceptronFreeEnergy f x} := by
        rw [← (hX N).map_eq, Measure.map_apply_of_aemeasurable (hX N).aemeasurable hs]
    _ ≤ (Measure.pi fun _ : Fin (M N) => ν N) {x | ENNReal.ofReal (Real.exp ((c + 1) * M N)) ≤
          ENNReal.ofReal (Real.exp (perceptronFreeEnergy f x))} := measure_mono fun x hx =>
        mem_ofPred.2 (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mem_ofPred.1 hx)))
    _ ≤ (∫⁻ x, ENNReal.ofReal (Real.exp (perceptronFreeEnergy f x))
          ∂(Measure.pi fun _ : Fin (M N) => ν N)) / ENNReal.ofReal (Real.exp ((c + 1) * M N)) :=
        meas_ge_le_lintegral_div (by fun_prop) (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp c) ^ M N / ENNReal.ofReal (Real.exp ((c + 1) * M N)) := by
        gcongr
        exact lintegral_exp_perceptronFreeEnergy_le (M N) (ν N) hf hN
    _ = ENNReal.ofReal (Real.exp (-M N)) := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul,
          ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
        congr 2
        ring
    _ ≤ ENNReal.ofReal (Real.exp (N * -(α / 2))) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))

end SpinGlasses
