/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiMeasureSupport
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ZeroWeightSecondMoment
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctionalOfLaw

/-!
# Without a field, zero belongs to the support of a Parisi measure

Let `m` be the smallest point of the support of a minimizer `μ` of the Parisi functional, and
suppose that `m > 0`. Before the time `s = Cz m` the weight function of `μ` is `0`. If the terminal
function is even, the second moment `G` of the derivative satisfies `G t ≤ t G s / s` for `t ≤ s`,
and this inequality is strict for small `t`. The first-order condition gives `G s ≤ m`, and
`Cz x ≤ x Cz m / m` because `Cz` is convex with `Cz 0 = 0`. So `G (Cz x) ≤ x` for `x ≤ m`, and the
potential, whose derivative is `(x - G (Cz x)) * Cz' x`, is nondecreasing and not constant on
`[0, m]`. This contradicts the minimality of the potential at `m`.

## Main results

* `SpinGlasses.zero_mem_support_of_forall_parisiFunctionalOfLaw_le`: `0` belongs to the support.

## References

* A. Auffinger, W.-K. Chen, *On properties of Parisi measures*, 2015, Theorem 1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {f Cz Cy c : ℝ → ℝ} {D₂ : ℝ}

/-- The second moment of the derivative at the time `s` for the law `μ`. -/
local notation "𝔾[" f ", " Cz ", " μ "; " s "]" => parisiDerivSecondMomentOfWeight f (Cz 1)
  (fun t => Measure.real (Measure.map (fun x : Icc (0 : ℝ) 1 => Cz x) μ) (Iic t)) s

/-- The weight function of `μ` vanishes before the time `Cz m` of the smallest point `m` of the
support. -/
private theorem weight_eq_zero_of_isLeast_support (hzm : MonotoneOn Cz (Icc 0 1))
    (hzc : ContinuousOn Cz (Icc 0 1)) {μ : Measure (Icc (0 : ℝ) 1)} {m : Icc (0 : ℝ) 1}
    (hm : IsLeast μ.support m) {t : ℝ} (ht : t < Cz m) :
    (μ.map fun x : Icc (0 : ℝ) 1 => Cz x).real (Iic t) = 0 := by
  have hmeas : Measurable fun x : Icc (0 : ℝ) 1 => Cz x := (hzc.domRestrict).measurable
  rw [measureReal_def, Measure.map_apply hmeas measurableSet_Iic]
  have hsub : (fun x : Icc (0 : ℝ) 1 => Cz x) ⁻¹' Iic t ⊆ μ.supportᶜ := fun x hx hxs =>
    (hzm m.property x.property (hm.2 hxs)).not_gt (lt_of_le_of_lt hx ht)
  rw [measure_mono_null hsub μ.measure_compl_support, ENNReal.toReal_zero]

/-- If the second moment `G` of the derivative is at most `m` at the time `Cz m` of the smallest
point `m > 0` of the support, then `G (Cz x) ≤ x` for `x < m`, with a strict inequality for small
`x`. -/
private theorem secondMoment_le_of_isLeast_support {D : ℝ} (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hfe : f.Even) (hz : ConvexOn ℝ (Icc 0 1) Cz)
    (hz0 : Cz 0 = 0) (hzs : StrictMonoOn Cz (Icc 0 1)) (hzc : ContinuousOn Cz (Icc 0 1))
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ] {m : Icc (0 : ℝ) 1}
    (hm : IsLeast μ.support m) (hG0 : 0 < 𝔾[f, Cz, μ; Cz m]) (hG : 𝔾[f, Cz, μ; Cz m] ≤ m) {x : ℝ}
    (hx : x ∈ Ioo 0 (m : ℝ)) :
    𝔾[f, Cz, μ; Cz x] ≤ x ∧ (Cz x ≤ Cz m / 2 → 𝔾[f, Cz, μ; Cz x] < x) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hm0 := hx.1.trans hx.2
  have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans m.property.2⟩
  have hT : 0 < Cz 1 := hz0 ▸ hzs h01 h11 one_pos
  have hs : 0 < Cz m := hz0.symm.trans_lt (hzs h01 m.property hm0)
  have hzx : 0 < Cz x := hz0 ▸ hzs h01 hx1 hx.1
  have hzm := hzs.monotoneOn
  have hs1 : Cz m ∈ Icc 0 (Cz 1) := ⟨hs.le, hzm m.property h11 m.property.2⟩
  have hw := weight_map_variance hzm μ
  have hw0 (u : ℝ) (hu : u ∈ Ico 0 (Cz m)) := weight_eq_zero_of_isLeast_support hzm hzc hm hu.2
  have hconv : Cz x * m ≤ Cz m * x := by
    have h := hz.2 h01 m.property (sub_nonneg.2 (div_le_one_of_le₀ hx.2.le hm0.le))
      (div_nonneg hx.1.le hm0.le) (sub_add_cancel 1 (x / m))
    simp only [smul_eq_mul, mul_zero, zero_add, hz0, div_mul_cancel₀ x hm0.ne'] at h
    calc Cz x * m ≤ x / m * Cz m * m := mul_le_mul_of_nonneg_right h hm0.le
      _ = Cz m * x := by field_simp
  refine ⟨le_of_mul_le_mul_left ?_ hs, fun hxs => lt_of_mul_lt_mul_left ?_ hs.le⟩
  · calc Cz m * 𝔾[f, Cz, μ; Cz x] ≤ Cz x * 𝔾[f, Cz, μ; Cz m] :=
          parisiDerivSecondMomentOfWeight_mul_le_of_eq_zero hf hD hf' hD₂ hfe hw.1 hw.2 hT hs1 hw0
            hzx.le (hzm hx1 m.property hx.2.le)
      _ ≤ Cz x * m := mul_le_mul_of_nonneg_left hG hzx.le
      _ ≤ Cz m * x := hconv
  · have hhalf := two_mul_parisiDerivSecondMomentOfWeight_half_lt hf hD hf' hD₂ hfe hw.1 hw.2 hT
      hs1 hw0 hG0
    have hlin := parisiDerivSecondMomentOfWeight_mul_le_of_eq_zero hf hD hf' hD₂ hfe hw.1 hw.2 hT
      (s := Cz m / 2) ⟨(half_pos hs).le, (half_le_self hs.le).trans hs1.2⟩
        (fun u hu => hw0 u ⟨hu.1, hu.2.trans (half_lt_self hs)⟩) hzx.le hxs
    calc Cz m * 𝔾[f, Cz, μ; Cz x] ≤ Cz x * (2 * 𝔾[f, Cz, μ; Cz m / 2]) := by linarith
      _ < Cz x * m := mul_lt_mul_of_pos_left (hhalf.trans_le hG) hzx
      _ ≤ Cz m * x := hconv

/-- A function on `[0, m]` with a nonnegative derivative that is positive somewhere takes a larger
value at `m` than at `0`. -/
private theorem lt_of_hasDerivAt_nonneg {F F' : ℝ → ℝ} {m x : ℝ} (hF : ContinuousOn F (Icc 0 m))
    (hd : ∀ y ∈ Ioo 0 m, HasDerivAt F (F' y) y) (h0 : ∀ y ∈ Ioo 0 m, 0 ≤ F' y) (hx : x ∈ Ioo 0 m)
    (hpos : 0 < F' x) : F 0 < F m := by
  have hm0 := (hx.1.trans hx.2).le
  have hmono : MonotoneOn F (Icc 0 m) := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hF
    (fun y hy => (hd y (by rwa [interior_Icc] at hy)).differentiableAt.differentiableWithinAt)
      fun y hy => by
        rw [interior_Icc] at hy
        rw [(hd y hy).deriv]
        exact h0 y hy
  refine (hmono ⟨le_rfl, hm0⟩ ⟨hm0, le_rfl⟩ hm0).lt_of_ne fun h => hpos.ne' ?_
  have hconst : F =ᶠ[𝓝 x] fun _ => F 0 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact le_antisymm (h ▸ hmono ⟨hy.1.le, hy.2.le⟩ ⟨hm0, le_rfl⟩ hy.2.le)
      (hmono ⟨le_rfl, hm0⟩ ⟨hy.1.le, hy.2.le⟩ hy.1.le)
  rw [← (hd x hx).deriv, hconst.deriv_eq, deriv_const]

private theorem exists_mem_Ioo_le_half {F : ℝ → ℝ} {m : ℝ} (hF : ContinuousWithinAt F (Icc 0 m) 0)
    (h0 : F 0 = 0) (hm : 0 < m) (hFm : 0 < F m) : ∃ x ∈ Ioo 0 m, F x ≤ F m / 2 := by
  have h := hF.tendsto.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  rw [h0, nhdsWithin_Ioo_eq_nhdsGT hm] at h
  obtain ⟨x, h1, h2⟩ := ((h.eventually_lt_const (half_pos hFm)).and (Ioo_mem_nhdsGT hm)).exists
  exact ⟨x, h2, h1.le⟩

/-- **Without a field, `0` belongs to the support of every minimizer of the Parisi functional.** The
terminal function `f` is even and convex with `|f'| ≤ 1`, for instance `log (2 cosh x)`. The
function `Cz` is convex on `[0, 1]` with `Cz 0 = 0` and with a derivative `c` that is positive on
`(0, 1]`, and `Cy' x = x * c x`. In a mixed `p`-spin model `Cz = ξ'` and `Cy x = x * ξ' x - ξ x`. -/
theorem zero_mem_support_of_forall_parisiFunctionalOfLaw_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ 1) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hfc : ConvexOn ℝ univ f) (hfe : f.Even)
    (hz : ConvexOn ℝ (Icc 0 1) Cz) (hz0 : Cz 0 = 0) (hc : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < c x)
    (hCz : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Cz (c x) (Icc 0 1) x)
    (hCy : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Cy (x * c x) (Icc 0 1) x)
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : ∀ ν : ProbabilityMeasure (Icc (0 : ℝ) 1),
      parisiFunctionalOfLaw f Cz Cy μ ≤ parisiFunctionalOfLaw f Cz Cy ν) :
    ⟨0, left_mem_Icc.2 zero_le_one⟩ ∈ μ.support := by
  have hzc : ContinuousOn Cz (Icc 0 1) := fun x hx => (hCz x hx).continuousWithinAt
  have hyc : ContinuousOn Cy (Icc 0 1) := fun x hx => (hCy x hx).continuousWithinAt
  have hzs : StrictMonoOn Cz (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc 0 1) hzc
    fun x hx => by
      rw [interior_Icc] at hx
      rw [((hCz x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]
      exact hc x (Ioo_subset_Ioc_self hx)
  have hzm := hzs.monotoneOn
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨m, hm⟩ := μ.isClosed_support.isCompact.exists_isLeast (Measure.nonempty_support
    (IsProbabilityMeasure.ne_zero μ))
  rcases m.property.1.eq_or_lt with hm0 | hm0
  · rw [show (⟨0, _⟩ : Icc (0 : ℝ) 1) = m from Subtype.ext hm0]
    exact hm.1
  have hs : 0 < Cz m := hz0.symm.trans_lt (hzs h01 m.property hm0)
  have hcm : (m : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨hm0, m.property.2⟩
  -- the second moment at the time `Cz m`
  have hG0 := le_parisiDerivSecondMomentOfWeight_of_mem_support hzm hz0.ge hf hD hf' hD₂ hfc hzc
    hyc hμ hm.1 (hc m hcm) (hCz m m.property) (hCy m m.property)
  have hG : 𝔾[f, Cz, μ; Cz m] ≤ m := by
    rcases m.property.2.eq_or_lt with h | h
    · have hw := weight_map_variance hzm μ
      have hle := (parisiDerivSecondMomentOfWeight_mem_Icc hf hD hf' hD₂ hw.1 hw.2
        ⟨hs.le, hzm m.property (right_mem_Icc.2 zero_le_one) m.property.2⟩).2
      exact hle.trans_eq (by rw [one_pow, h])
    · exact (parisiDerivSecondMomentOfWeight_eq_of_mem_support hzm hz0.ge hf hD hf' hD₂ hfc hzc
        hyc hμ hm.1 (hc m hcm) (hCz m m.property) (hCy m m.property) h).le
  have hle {x : ℝ} (hx : x ∈ Ioo 0 (m : ℝ)) := secondMoment_le_of_isLeast_support hf hD hf' hD₂ hfe
    hz hz0 hzs hzc hm (hm0.trans_le hG0) hG hx
  have hd {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :=
    hasDerivWithinAt_parisiPotential hzm hz0.ge hf hD hf' hD₂ (μ := μ) hx (hCz x hx) (hCy x hx)
  have h1 {x : ℝ} (hx : x ∈ Ioo 0 (m : ℝ)) : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨hx.1, hx.2.trans_le m.property.2⟩
  have hcx {x : ℝ} (hx : x ∈ Ioo 0 (m : ℝ)) : 0 < c x := hc x (Ioo_subset_Ioc_self (h1 hx))
  obtain ⟨x, hx, hxs⟩ : ∃ x ∈ Ioo 0 (m : ℝ), Cz x ≤ Cz m / 2 :=
    exists_mem_Ioo_le_half ((hzc 0 h01).mono (Icc_subset_Icc_right m.property.2)) hz0 hm0 hs
  refine absurd ((forall_parisiFunctionalOfLaw_le_iff hzm hz0.ge hf hD hf' hD₂ hfc hyc μ).1 hμ 0
    h01) (not_le.2 ?_)
  rw [← parisiPotential_eq_of_mem_support hzm hz0.ge hf hD hf' hD₂ hfc hyc hzc hμ hm.1]
  refine lt_of_hasDerivAt_nonneg (fun y hy => ?_) (fun y hy => (hd (Ioo_subset_Icc_self
    (h1 hy))).hasDerivAt (Icc_mem_nhds hy.1 (h1 hy).2)) (fun y hy => ?_) hx ?_
  · exact (hd ⟨hy.1, hy.2.trans m.property.2⟩).continuousWithinAt.mono
      (Icc_subset_Icc_right m.property.2)
  · rw [← sub_mul]
    exact mul_nonneg (sub_nonneg.2 (hle hy).1) (hcx hy).le
  · rw [← sub_mul]
    exact mul_pos (sub_pos.2 ((hle hx).2 hxs)) (hcx hx)

end SpinGlasses
