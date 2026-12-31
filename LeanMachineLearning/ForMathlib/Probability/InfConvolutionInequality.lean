/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Transport-entropy inequalities and inf-convolution inequalities

Fix probability measures `μ` on `X` and `ρ` on `Y`, and a cost `c` on `X × Y`. The transport-entropy
inequality `transportCost c ν ρ ≤ D(ν ‖ μ)`, for all probability measures `ν` on `X`, is equivalent
to an exponential inequality for `μ` and `ρ` alone: `∫ exp φ dμ ≤ exp (- ∫ ψ dρ)` whenever
`φ x + ψ y ≤ c (x, y)`. This is Kantorovich duality combined with the duality between the relative
entropy and the logarithm of the exponential moment. The largest `φ` for a given `ψ = -f` is the
inf-convolution `x ↦ ⨅ y, f y + c (x, y)`.

## Main results

* `TauCeti.lintegral_exp_le_of_forall_transportCost_le_klDiv`: a transport-entropy inequality gives
  the exponential inequality for every measurable `φ` and every integrable `ψ`, for any cost.
* `TauCeti.forall_transportCost_le_klDiv_iff`: the equivalence on Polish spaces, for a lower
  semicontinuous cost, with bounded continuous test functions.
* `TauCeti.forall_transportCost_le_klDiv_iff_iInf`: the same with the inf-convolution.
* `TauCeti.forall_wassersteinEDist_rpow_le_iff_iInf`: `W_p ^ p ≤ κ D` is equivalent to the
  inf-convolution inequality for the cost `d ^ p / κ`.

## References

* R. van Handel, *Probability in High Dimension*, Theorem 4.8 and Problem 4.14.
-/

open InformationTheory MeasureTheory Real Set Filter
open scoped BoundedContinuousFunction ENNReal NNReal Topology

public section

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ρ : Measure Y}
  [IsProbabilityMeasure μ] {c : X × Y → ℝ≥0∞} {φ : X → ℝ} {ψ : Y → ℝ}

/-- The exponential inequality for a first potential which is bounded above: test the
transport-entropy inequality with the tilted measure `μ.tilted φ`. -/
private theorem integral_exp_le_of_forall_transportCost_le_klDiv
    (h : ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
      transportCost c ν ρ ≤ klDiv ν μ)
    (hφ : AEMeasurable φ μ) {M : ℝ} (hM : ∀ x, φ x ≤ M) (hψ : Integrable ψ ρ)
    (hfeas : DualFeasible (fun z ↦ (c z : EReal)) φ ψ) :
    ∫ x, exp (φ x) ∂μ ≤ exp (-∫ y, ψ y ∂ρ) := by
  have hexp : Integrable (fun x ↦ exp (φ x)) μ := .of_mem_Icc 0 (exp M) hφ.exp
    (ae_of_all _ fun x ↦ ⟨(exp_pos _).le, exp_le_exp.2 (hM x)⟩)
  have hν : IsProbabilityMeasure (μ.tilted φ) := isProbabilityMeasure_tilted hexp
  have hφν : Integrable φ (μ.tilted φ) := by
    rw [integrable_tilted_iff hexp]
    refine .of_mem_Icc (-1) (exp M * |M|) (hφ.exp.mul hφ) (ae_of_all _ fun x ↦ ⟨?_, ?_⟩)
    · have h1 := add_one_le_exp (-φ x)
      have h2 : exp (φ x) * exp (-φ x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      simp only [smul_eq_mul]
      nlinarith [exp_pos (φ x)]
    · exact (mul_le_mul_of_nonneg_left ((hM x).trans (le_abs_self M)) (exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right (exp_le_exp.2 (hM x)) (abs_nonneg M))
  have hfin : klDiv (μ.tilted φ) μ ≠ ∞ := klDiv_tilted_left_ne_top hφν
  have hKL := toReal_klDiv_tilted_right hφν hexp hfin
  rw [klDiv_self, ENNReal.toReal_zero] at hKL
  have hle := (hfeas.ofReal_kantorovichDualValue_le_transportCost hφν hψ).trans (h _ hν hfin)
  rw [ENNReal.ofReal_le_iff_le_toReal hfin, kantorovichDualValue_def] at hle
  rw [← log_le_iff_le_exp (integral_exp_pos hexp)]
  linarith

/-- **A transport-entropy inequality implies an exponential inequality for dual pairs.** If
`transportCost c ν ρ ≤ D(ν ‖ μ)` for all probability measures `ν`, and `φ x + ψ y ≤ c (x, y)`, then
`∫ exp φ dμ ≤ exp (- ∫ ψ dρ)`. The cost is arbitrary and nothing is assumed about the size of
`φ`. -/
theorem lintegral_exp_le_of_forall_transportCost_le_klDiv
    (h : ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
      transportCost c ν ρ ≤ klDiv ν μ)
    (hφ : AEMeasurable φ μ) (hψ : Integrable ψ ρ)
    (hfeas : DualFeasible (fun z ↦ (c z : EReal)) φ ψ) :
    ∫⁻ x, ENNReal.ofReal (exp (φ x)) ∂μ ≤ ENNReal.ofReal (exp (-∫ y, ψ y ∂ρ)) := by
  have hm (n : ℕ) : AEMeasurable (fun x ↦ min (φ x) n) μ := hφ.min aemeasurable_const
  refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
    (f := fun (n : ℕ) x ↦ ENNReal.ofReal (exp (min (φ x) n))) (fun n ↦ (hm n).exp.ennreal_ofReal)
    (ae_of_all _ fun x n m hnm ↦ ?_) (ae_of_all _ fun x ↦ ?_)) fun n ↦ ?_
  · exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (min_le_min_left _ (Nat.cast_le.2 hnm)))
  · obtain ⟨N, hN⟩ := exists_nat_ge (φ x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [min_eq_left (hN.trans (Nat.cast_le.2 hn))]
  · have hfeas' : DualFeasible (fun z ↦ (c z : EReal)) (fun x ↦ min (φ x) n) ψ :=
      dualFeasible_iff_ofReal_add_le.2 fun x y ↦ (ENNReal.ofReal_le_ofReal
        (add_le_add_left (min_le_left _ _) _)).trans (dualFeasible_iff_ofReal_add_le.1 hfeas x y)
    have hexp : Integrable (fun x ↦ exp (min (φ x) n)) μ := .of_mem_Icc 0 (exp n) (hm n).exp
      (ae_of_all _ fun x ↦ ⟨(exp_pos _).le, exp_le_exp.2 (min_le_right _ _)⟩)
    rw [← ofReal_integral_eq_lintegral_ofReal hexp (ae_of_all _ fun x ↦ (exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (integral_exp_le_of_forall_transportCost_le_klDiv h (hm n)
      (fun x ↦ min_le_right _ _) hψ hfeas')

section Polish

variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] [IsProbabilityMeasure ρ]

/-- **Transport-entropy inequalities in dual form.** On Polish spaces, for a lower semicontinuous
cost, `transportCost c ν ρ ≤ D(ν ‖ μ)` holds for all probability measures `ν` if and only if
`∫ exp φ dμ ≤ exp (- ∫ ψ dρ)` for all bounded continuous `φ` and `ψ` with
`φ x + ψ y ≤ c (x, y)`. -/
theorem forall_transportCost_le_klDiv_iff (hc : LowerSemicontinuous c) :
    (∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ → transportCost c ν ρ ≤ klDiv ν μ) ↔
      ∀ (φ : X →ᵇ ℝ) (ψ : Y →ᵇ ℝ), DualFeasible (fun z ↦ (c z : EReal)) φ ψ →
        ∫⁻ x, ENNReal.ofReal (exp (φ x)) ∂μ ≤ ENNReal.ofReal (exp (-∫ y, ψ y ∂ρ)) := by
  refine ⟨fun h φ ψ hfeas ↦ lintegral_exp_le_of_forall_transportCost_le_klDiv h
    φ.continuous.aemeasurable (ψ.integrable ρ) hfeas, fun h ν _ hν ↦ ?_⟩
  refine (isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous hc).2 ?_
  rintro r ⟨φ, ψ, hfeas, rfl⟩
  have hexp : Integrable (fun x ↦ exp (φ x)) μ :=
    .of_mem_Icc 0 (exp ‖φ‖) φ.continuous.measurable.exp.aemeasurable (ae_of_all _ fun x ↦
      ⟨(exp_pos _).le, exp_le_exp.2 ((le_norm_self _).trans (φ.norm_coe_le_norm x))⟩)
  have hle := h φ ψ hfeas
  rw [← ofReal_integral_eq_lintegral_ofReal hexp (ae_of_all _ fun x ↦ (exp_pos _).le),
    ENNReal.ofReal_le_ofReal_iff (exp_pos _).le, ← log_le_iff_le_exp (integral_exp_pos hexp)] at hle
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (ofReal_integral_sub_log_integral_exp_le_klDiv (φ.integrable ν) hexp)
  rw [kantorovichDualValue_def]
  linarith

end Polish

section InfConvolution

variable {c : X × Y → ℝ} {f : Y → ℝ}

/-- **A transport-entropy inequality implies an inf-convolution inequality**, for every integrable
`f` whose inf-convolution is finite, and for every cost which is upper semicontinuous in the first
variable. The inf-convolution is then upper semicontinuous, hence measurable, whatever `f` is. -/
theorem lintegral_exp_iInf_le_of_forall_transportCost_le_klDiv [TopologicalSpace X]
    [OpensMeasurableSpace X]
    (hc0 : ∀ z, 0 ≤ c z) (hc : ∀ y, UpperSemicontinuous fun x ↦ c (x, y))
    (h : ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
      transportCost (fun z ↦ ENNReal.ofReal (c z)) ν ρ ≤ klDiv ν μ)
    (hf : Integrable f ρ) (hb : ∀ x, BddBelow (range fun y ↦ f y + c (x, y))) :
    ∫⁻ x, ENNReal.ofReal (exp (⨅ y, (f y + c (x, y)))) ∂μ ≤
      ENNReal.ofReal (exp (∫ y, f y ∂ρ)) := by
  have hm : UpperSemicontinuous fun x ↦ ⨅ y, (f y + c (x, y)) :=
    upperSemicontinuous_ciInf hb fun y ↦ upperSemicontinuous_const.add (hc y)
  have hfeas : DualFeasible (fun z ↦ ((ENNReal.ofReal (c z) : ℝ≥0∞) : EReal))
      (fun x ↦ ⨅ y, (f y + c (x, y))) (fun y ↦ -f y) :=
    (dualFeasible_ofReal_iff hc0 _ _).2 fun x y ↦ by linarith [ciInf_le (hb x) y]
  simpa only [Pi.neg_apply, integral_neg, neg_neg] using
    lintegral_exp_le_of_forall_transportCost_le_klDiv h hm.measurable.aemeasurable hf.neg hfeas

/-- **Transport-entropy inequalities and inf-convolution inequalities are equivalent** on Polish
spaces, for a continuous nonnegative cost: `transportCost c ν ρ ≤ D(ν ‖ μ)` for all probability
measures `ν` if and only if `∫ exp (⨅ y, f y + c (x, y)) dμ(x) ≤ exp (∫ f dρ)` for all bounded
continuous `f`. -/
theorem forall_transportCost_le_klDiv_iff_iInf [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] [IsProbabilityMeasure ρ]
    (hc0 : ∀ z, 0 ≤ c z) (hc : Continuous c) :
    (∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
      transportCost (fun z ↦ ENNReal.ofReal (c z)) ν ρ ≤ klDiv ν μ) ↔
      ∀ f : Y →ᵇ ℝ, ∫⁻ x, ENNReal.ofReal (exp (⨅ y, (f y + c (x, y)))) ∂μ ≤
        ENNReal.ofReal (exp (∫ y, f y ∂ρ)) := by
  have hb (f : Y →ᵇ ℝ) (x : X) : BddBelow (range fun y ↦ f y + c (x, y)) :=
    ⟨-‖f‖, forall_mem_range.2 fun y ↦
      (f.neg_norm_le_apply y).trans (le_add_of_nonneg_right (hc0 _))⟩
  refine ⟨fun h f ↦ lintegral_exp_iInf_le_of_forall_transportCost_le_klDiv hc0
    (fun y ↦ (hc.comp (by fun_prop)).upperSemicontinuous) h (f.integrable ρ) (hb f), fun h ↦ ?_⟩
  have : Nonempty Y := nonempty_of_isProbabilityMeasure ρ
  refine (forall_transportCost_le_klDiv_iff
    (ENNReal.continuous_ofReal.comp hc).lowerSemicontinuous).2 fun φ ψ hfeas ↦ ?_
  have hle := h (-ψ)
  simp only [FunLike.coe_neg, Pi.neg_apply, integral_neg] at hle
  refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)).trans hle
  exact le_ciInf fun y ↦ by linarith [(dualFeasible_ofReal_iff hc0 _ _).1 hfeas x y]

end InfConvolution

section Wasserstein

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} {κ : ℝ≥0}

/-- The inequality `W_p ^ p ≤ κ D`, as a transport-entropy inequality for the cost `d ^ p / κ`. -/
theorem wassersteinEDist_rpow_le_mul_klDiv_iff [OpensMeasurableSpace X]
    [SecondCountableTopology X] (hp0 : p ≠ 0) (hp : p ≠ ∞) (hκ : κ ≠ 0)
    (ν : Measure X) :
    wassersteinEDist p ν μ ^ p.toReal ≤ κ * klDiv ν μ ↔
      transportCost (fun z ↦ ENNReal.ofReal (dist z.1 z.2 ^ p.toReal / κ)) ν μ ≤ klDiv ν μ := by
  have hκ' : (κ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hκ
  have hd (z : X × X) : ENNReal.ofReal (dist z.1 z.2 ^ p.toReal) = edist z.1 z.2 ^ p.toReal := by
    rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg ENNReal.toReal_nonneg, ← edist_dist]
  have hκi : ENNReal.ofReal ((κ : ℝ)⁻¹) = (κ : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_coe_nnreal]
  have hc : (fun z : X × X ↦ ENNReal.ofReal (dist z.1 z.2 ^ p.toReal / κ)) =
      fun z ↦ (κ : ℝ≥0∞)⁻¹ * edist z.1 z.2 ^ p.toReal := by
    funext z
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), hκi, hd]
  rw [hc, transportCost_const_mul (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top)
    (ENNReal.inv_ne_top.2 hκ'), wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp,
    ENNReal.inv_mul_le_iff hκ' ENNReal.coe_ne_top]

/-- **`W_p ^ p ≤ κ D` implies an inf-convolution inequality** for the cost `d ^ p / κ` and for every
integrable `f` whose inf-convolution is finite. -/
theorem lintegral_exp_iInf_le_of_forall_wassersteinEDist_rpow_le [OpensMeasurableSpace X]
    [SecondCountableTopology X] [IsProbabilityMeasure μ]
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (hκ : κ ≠ 0)
    (h : ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
      wassersteinEDist p ν μ ^ p.toReal ≤ κ * klDiv ν μ)
    {f : X → ℝ} (hf : Integrable f μ)
    (hb : ∀ x, BddBelow (range fun y ↦ f y + dist x y ^ p.toReal / κ)) :
    ∫⁻ x, ENNReal.ofReal (exp (⨅ y, (f y + dist x y ^ p.toReal / κ))) ∂μ ≤
      ENNReal.ofReal (exp (∫ y, f y ∂μ)) :=
  lintegral_exp_iInf_le_of_forall_transportCost_le_klDiv
    (c := fun z : X × X ↦ dist z.1 z.2 ^ p.toReal / κ) (fun z ↦ by positivity)
    (fun y ↦ Continuous.upperSemicontinuous (((continuous_id.dist continuous_const).rpow_const
      fun _ ↦ Or.inr ENNReal.toReal_nonneg).div_const _))
    (fun ν hν hfin ↦ (wassersteinEDist_rpow_le_mul_klDiv_iff hp0 hp hκ ν).1 (h ν hν hfin)) hf hb

/-- **Transportation inequalities as inf-convolution inequalities.** On a Polish space,
`W_p(ν, μ) ^ p ≤ κ D(ν ‖ μ)` for all probability measures `ν` if and only if
`∫ exp (⨅ y, f y - ∫ f dμ + d(x, y) ^ p / κ) dμ(x) ≤ 1` for all bounded continuous `f`. The
inequality `T₂(σ²)` is the case `p = 2`, `κ = 2 σ²`. -/
theorem forall_wassersteinEDist_rpow_le_iff_iInf [PolishSpace X] [BorelSpace X]
    [IsProbabilityMeasure μ] (hp0 : p ≠ 0) (hp : p ≠ ∞) (hκ : κ ≠ 0) :
    (∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
      wassersteinEDist p ν μ ^ p.toReal ≤ κ * klDiv ν μ) ↔
      ∀ f : X →ᵇ ℝ,
        ∫⁻ x, ENNReal.ofReal (exp (⨅ y, (f y - ∫ z, f z ∂μ + dist x y ^ p.toReal / κ))) ∂μ ≤ 1 := by
  have hc : Continuous fun z : X × X ↦ dist z.1 z.2 ^ p.toReal / κ :=
    (continuous_dist.rpow_const fun _ ↦ Or.inr ENNReal.toReal_nonneg).div_const _
  simp only [wassersteinEDist_rpow_le_mul_klDiv_iff hp0 hp hκ]
  rw [forall_transportCost_le_klDiv_iff_iInf (c := fun z : X × X ↦ dist z.1 z.2 ^ p.toReal / κ)
    (fun z ↦ by positivity) hc]
  constructor
  · intro h f
    have hle := h (f - BoundedContinuousFunction.const X (∫ z, f z ∂μ))
    simpa [integral_sub (f.integrable μ) (integrable_const _)] using hle
  · intro h f
    have : Nonempty X := nonempty_of_isProbabilityMeasure μ
    have hb (x : X) : BddBelow (range fun y ↦ f y - ∫ z, f z ∂μ + dist x y ^ p.toReal / κ) :=
      ⟨-‖f‖ - ∫ z, f z ∂μ, forall_mem_range.2 fun y ↦ by
        have h1 := f.neg_norm_le_apply y
        have h2 : 0 ≤ dist x y ^ p.toReal / κ := by positivity
        linarith⟩
    have hshift (x : X) : ⨅ y, (f y + dist x y ^ p.toReal / κ) =
        (∫ z, f z ∂μ) + ⨅ y, (f y - ∫ z, f z ∂μ + dist x y ^ p.toReal / κ) := by
      rw [← OrderIso.addLeft_apply, (OrderIso.addLeft _).map_ciInf (hb x)]
      exact iInf_congr fun y ↦ by rw [OrderIso.addLeft_apply]; ring
    simp only [hshift, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_of_le_one_right' (h f)

end Wasserstein

end TauCeti

end
