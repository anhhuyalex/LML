/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianPoincareRademacher
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LocalShiftCLT
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-!
# The margin of a Hebbian treelike committee machine

A treelike committee machine with `K` branches, fixed readout `v`, activation `g` and Hebbian
branch weights has, on a stored pattern with label `y`, the preactivations
`sⱼ (Cⱼ + y h / √K)`, where `sⱼ = ±1` is the sign of `vⱼ`, `h = 1 / √α` and the crosstalks `Cⱼ`
are independent normalised Rademacher sums (up to the factor `√((P - 1) / P)`). We take the
sequential limit: first the number of inputs per branch, then the number of branches.

## Main results

* `ProbabilityTheory.tendstoInDistribution_hebbianCommittee_inputs`: for fixed `K` the crosstalks
  may be replaced by independent standard Gaussians.
* `ProbabilityTheory.tendstoInDistribution_hebbianCommittee_width`: the centred internal field
  converges to `N (y h a E [Z g (Z)], σ² Var g (Z))`, with `a = lim ∑ vⱼ sⱼ / K` and
  `σ² = lim ∑ vⱼ² / K`.
* `ProbabilityTheory.tendsto_measureReal_hebbianCommittee_margin`: the probability that a stored
  pattern is classified with margin `κ`.

## References

* J. A. Zavatone-Veth, *Exactly solvable models of neural networks*, PhD thesis, Harvard
  University, 2024, Chapter 7.
-/

public section

open Filter MeasureTheory TauCeti.Probability
open scoped Topology

namespace ProbabilityTheory

local notation "γ" => gaussianReal 0 1

/-- Independent normalised Rademacher sums converge jointly to independent standard Gaussians. -/
theorem tendstoInDistribution_pi_inv_sqrt_mul_sum_rademacherMeasure {κ : Type*} [Fintype κ]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    TendstoInDistribution
      (fun i (ω : κ → ℕ → ℝ) j => (√(m i : ℝ))⁻¹ * ∑ k ∈ Finset.range (m i), ω j k) atTop
      (id : (κ → ℝ) → κ → ℝ)
      (fun _ => Measure.pi fun _ : κ => Measure.infinitePi fun _ : ℕ => rademacherMeasure)
      (Measure.pi fun _ => γ) := by
  set P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => rademacherMeasure with hP
  have h1 := (tendstoInDistribution_inv_sqrt_mul_sum_rademacherMeasure.comp_tendsto hm).tendsto
  set S : ℕ → (ℕ → ℝ) → ℝ := fun i ω => (√(m i : ℝ))⁻¹ * ∑ k ∈ Finset.range (m i), ω k with hS
  have hSm (i : ℕ) : Measurable (S i) := by fun_prop
  refine ⟨fun i => (by fun_prop : Measurable fun (ω : κ → ℕ → ℝ) j => S i (ω j)).aemeasurable,
    aemeasurable_id, ?_⟩
  have (i : ℕ) : IsProbabilityMeasure (P.map (S i)) :=
    ⟨by rw [Measure.map_apply (hSm i) .univ, Set.preimage_univ, measure_univ]⟩
  have h := (ProbabilityMeasure.continuous_pi (α := fun _ : κ => ℝ)).tendsto
    (fun _ => (Measure.map id γ).toProbabilityMeasure) |>.comp (tendsto_pi_nhds.2 fun _ : κ => h1)
  have e1 (i : ℕ) : (Measure.pi fun _ : κ => P).map (fun ω j => S i (ω j)) =
      Measure.pi fun _ => P.map (S i) :=
    (Measure.pi_map_pi fun _ => (hSm i).aemeasurable)
  have e2 : (Measure.pi fun _ : κ => γ).map id = Measure.pi fun _ => Measure.map id γ := by
    simp only [Measure.map_id]
  convert h using 2 with i
  · exact Subtype.ext (e1 i)
  · exact Subtype.ext e2

variable {g : ℝ → ℝ}

/-- **Infinitely many inputs per branch**: the crosstalks become Gaussian. The activation only
needs to be almost everywhere continuous, so the sign function is allowed. -/
theorem tendstoInDistribution_hebbianCommittee_inputs {κ : Type*} [Fintype κ] (w s : κ → ℝ)
    (hs : ∀ j, s j ≠ 0) (hgm : Measurable g) (hgc : ∀ᵐ x, ContinuousAt g x) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {c d : ℕ → ℝ} {d₀ : ℝ} (hc : Tendsto c atTop (𝓝 1))
    (hd : Tendsto d atTop (𝓝 d₀)) :
    TendstoInDistribution
      (fun i (ω : κ → ℕ → ℝ) => ∑ j, w j *
        g (s j * (c i * ((√(m i : ℝ))⁻¹ * ∑ k ∈ Finset.range (m i), ω j k) + d i))) atTop
      (fun z : κ → ℝ => ∑ j, w j * g (s j * (z j + d₀)))
      (fun _ => Measure.pi fun _ : κ => Measure.infinitePi fun _ : ℕ => rademacherMeasure)
      (Measure.pi fun _ => γ) := by
  set φ : (κ → ℝ) × ℝ × ℝ → κ → ℝ := fun p j => s j * (p.2.1 * p.1 j + p.2.2) with hφ
  have hφc : Continuous φ := by fun_prop
  have hV := (tendstoInDistribution_pi_inv_sqrt_mul_sum_rademacherMeasure (κ := κ) hm
    ).continuous_comp_prodMk_of_tendstoInMeasure_const hφc (c := (1, d₀))
    (Y := fun i _ => (c i, d i))
    (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (.of_forall fun _ => hc.prodMk_nhds hd))
    (fun _ => aemeasurable_const)
  have hac (j : κ) : ∀ᵐ z ∂Measure.pi fun _ : κ => γ, ContinuousAt g (s j * (1 * z j + d₀)) := by
    have hq : QuasiMeasurePreserving (fun x : ℝ => s j * (1 * x + d₀)) γ volume := by
      refine ⟨by fun_prop, ?_⟩
      refine ((gaussianReal_absolutelyContinuous 0 one_ne_zero).map (by fun_prop)).trans ?_
      have h : (fun x : ℝ => s j * (1 * x + d₀)) = (s j * ·) ∘ (· + d₀) := by
        funext x
        simp
      rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), map_add_right_eq_self,
        Real.map_volume_mul_left (hs j)]
      exact Measure.smul_absolutelyContinuous
    exact (hq.comp (measurePreserving_eval (fun _ : κ => γ) j).quasiMeasurePreserving).ae hgc
  refine hV.comp_of_ae_continuousAt (g := fun v : κ → ℝ => ∑ j, w j * g (v j))
    (fun _ => (by fun_prop : Measurable fun v : κ → ℝ => ∑ j, w j * g (v j)).aemeasurable) ?_
    |>.congr (fun _ => .rfl) (.of_forall fun z => ?_)
  · refine (ae_map_iff (by fun_prop) ?_).2 ?_
    · exact measurableSet_of_continuousAt _
    · filter_upwards [eventually_countable_forall.2 hac] with z hz
      refine tendsto_finsetSum _ fun j _ => (ContinuousAt.tendsto ?_).const_mul _
      exact ContinuousAt.comp (g := g) (f := fun v : κ → ℝ => v j) (hz j)
        (continuous_apply j).continuousAt
  · simp [hφ]

/-- Flipping the signs of independent standard Gaussians moves them from inside the shift. -/
private lemma map_sum_comp_mul_shift_pi_gaussianReal {κ : Type*} [Fintype κ] {g : ℝ → ℝ}
    (hgm : Measurable g) {s : κ → ℝ} (hs : ∀ j, s j = 1 ∨ s j = -1) (w : κ → ℝ) (e c : ℝ) :
    (Measure.pi fun _ : κ => γ).map (fun z => ∑ j, w j * (g (s j * (z j + e)) - c)) =
      (Measure.pi fun _ : κ => γ).map (fun z => ∑ j, w j * (g (z j + s j * e) - c)) := by
  have hT : MeasurePreserving (fun (z : κ → ℝ) (j : κ) => s j * z j)
      (Measure.pi fun _ => γ) (Measure.pi fun _ => γ) := by
    refine measurePreserving_pi _ _ fun j => ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul]
    congr 1
    · exact mul_zero _
    · ext
      rcases hs j with hj | hj <;> simp [hj]
  have hfun : (fun z : κ → ℝ => ∑ j, w j * (g (s j * (z j + e)) - c)) =
      (fun z => ∑ j, w j * (g (z j + s j * e) - c)) ∘ fun (z : κ → ℝ) (j : κ) => s j * z j := by
    funext z
    refine Finset.sum_congr rfl fun j _ => ?_
    beta_reduce
    rw [mul_add]
  rw [hfun, ← Measure.map_map (by fun_prop) hT.measurable, hT.map_eq]

variable {v s : ℕ → ℝ} {B a σ h : ℝ}

/-- **The internal field of a wide Hebbian committee machine** (thesis, Section 7.3). -/
theorem tendstoInDistribution_hebbianCommittee_width (hgm : Measurable g) (hg : MemLp g 4 γ)
    (hv : ∀ j, |v j| ≤ B) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (ha : Tendsto (fun K : ℕ => (∑ j : Fin K, v j * s j) / K) atTop (𝓝 a))
    (hσ : Tendsto (fun K : ℕ => (∑ j : Fin K, v j ^ 2) / K) atTop (𝓝 σ)) :
    TendstoInDistribution
      (fun (K : ℕ) (z : Fin K → ℝ) => ∑ j : Fin K, v j / √K *
        (g (s j * (z j + h / √K)) - ∫ x, g x ∂γ)) atTop id
      (fun K => Measure.pi fun _ : Fin K => γ)
      (gaussianReal (h * a * ∫ x, x * g x ∂γ) (σ * Var[g; γ]).toNNReal) := by
  have habs (j : ℕ) : |s j| = 1 := by rcases hs j with hj | hj <;> simp [hj]
  have hB : 0 ≤ B := (abs_nonneg _).trans (hv 0)
  have hr : Tendsto (fun K : ℕ => (√(K : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hsmall {C : ℝ} {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ K : ℕ in atTop, C * (√(K : ℝ))⁻¹ ≤ δ := by
    have h := hr.const_mul C
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds hδ)
  have hsq (K : ℕ) : √(K : ℝ) ^ 2 = K := Real.sq_sqrt (Nat.cast_nonneg _)
  have key := tendstoInDistribution_sum_mul_comp_add_gaussianReal (ι := fun K => Fin K)
    (w := fun K j => v j / √K) (t := fun K j => s j * (h / √K)) (g := g) (s := σ) (b := h * a)
    hgm hg (fun δ hδ => ?_) (fun δ hδ => ?_) ?_ ?_ ?_
  · refine ⟨fun K => (by fun_prop : Measurable _).aemeasurable, key.aemeasurable_limit,
      key.tendsto.congr fun K => Subtype.ext ?_⟩
    exact (map_sum_comp_mul_shift_pi_gaussianReal (κ := Fin K) hgm (s := fun j => s j)
      (fun j => hs j) (fun j => v j / √K) _ _).symm
  · filter_upwards [hsmall (C := B) hδ] with K hK j
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right (hv j) (by positivity)).trans hK
  · filter_upwards [hsmall (C := |h|) hδ] with K hK j
    rwa [abs_mul, habs, one_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
  · refine hσ.congr fun K => ?_
    simp only [div_pow, hsq, Finset.sum_div]
  · refine (ha.const_mul h).congr fun K => ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : h * (v j * s j / √K ^ 2) = v j / √K * (s j * (h / √K)) := by ring
    rwa [hsq] at e
  · have hb : Tendsto (fun K : ℕ => h ^ 2 * B * (√(K : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using hr.const_mul (h ^ 2 * B)
    refine squeeze_zero (fun K => Finset.sum_nonneg fun j _ => by positivity) (fun K => ?_) hb
    have hterm (j : Fin K) : |v j / √K| * (s j * (h / √K)) ^ 2 ≤
        B / √K * (h ^ 2 / K) := by
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, ← sq_abs (s j), habs,
        one_pow, one_mul, hsq]
      gcongr
      exact hv j
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases eq_or_ne (K : ℝ) 0 with hK | hK
    · simp [hK]
    · exact le_of_eq (by field_simp)

/-- **The probability that a stored pattern has margin `κ`** (thesis (7.9)). The limit does not
depend on the label `y`, hence not on the bias of the labels. -/
theorem tendsto_measureReal_hebbianCommittee_margin (hgm : Measurable g) (hg : MemLp g 4 γ)
    (hv : ∀ j, |v j| ≤ B) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (ha : Tendsto (fun K : ℕ => (∑ j : Fin K, v j * s j) / K) atTop (𝓝 a))
    (hσ : Tendsto (fun K : ℕ => (∑ j : Fin K, v j ^ 2) / K) atTop (𝓝 σ))
    (hvar : 0 < σ * Var[g; γ]) {y : ℝ} (hy : y = 1 ∨ y = -1) (κ : ℝ) :
    Tendsto (fun K : ℕ => (Measure.pi fun _ : Fin K => γ).real
        {z | κ ≤ y * ∑ j : Fin K, v j / √K *
          (g (s j * (z j + y * h / √K)) - ∫ x, g x ∂γ)}) atTop
      (𝓝 ((gaussianReal (h * a * ∫ x, x * g x ∂γ) (σ * Var[g; γ]).toNNReal).real
        (Set.Ici κ))) := by
  have hy2 : y * y = 1 := by rcases hy with rfl | rfl <;> norm_num
  have hw := (tendstoInDistribution_hebbianCommittee_width (h := y * h) hgm hg hv hs ha hσ
    ).continuous_comp (continuous_const_mul y)
  set μ := gaussianReal (y * h * a * ∫ x, x * g x ∂γ) (σ * Var[g; γ]).toNNReal with hμ
  have hmap : μ.map (y * ·) =
      gaussianReal (h * a * ∫ x, x * g x ∂γ) (σ * Var[g; γ]).toNNReal := by
    rw [hμ, gaussianReal_map_const_mul]
    congr 1
    · linear_combination (h * a * ∫ x, x * g x ∂γ) * hy2
    · ext
      simp [sq, hy2]
  have hv0 : (σ * Var[g; γ]).toNNReal ≠ 0 := (Real.toNNReal_pos.2 hvar).ne'
  have hfr : μ ((fun x => y * x) ⁻¹' frontier (Set.Ici κ)) = 0 := by
    rw [frontier_Ici, ← Measure.map_apply (by fun_prop) (measurableSet_singleton κ), hmap]
    exact (nullSingletonClass_gaussianReal hv0).measure_singleton κ
  have hp := hw.tendsto_measure_preimage_of_null_frontier (s := Set.Ici κ) hfr
  have hlim : μ ((fun x => y * x) ⁻¹' Set.Ici κ) =
      gaussianReal (h * a * ∫ x, x * g x ∂γ) (σ * Var[g; γ]).toNNReal (Set.Ici κ) := by
    rw [← hmap, Measure.map_apply (by fun_prop) measurableSet_Ici]
  change Tendsto _ _ (𝓝 (μ ((fun x => y * x) ⁻¹' Set.Ici κ))) at hp
  rw [hlim] at hp
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hp

end ProbabilityTheory
