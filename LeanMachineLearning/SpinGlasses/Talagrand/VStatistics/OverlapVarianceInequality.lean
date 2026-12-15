/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AbsSqSub
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointContinuity
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceBase

/-!
# Section 5.5, second part: stability of `α r*` and the overlap inequality

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of (5.83) (Theorem 5.5.4).

* `SpinGlasses.exists_abs_sub_mul_integral_sq_le`: stability of `α r*` in `α` for general laws
  `μ`, `ν` and tilting map `θ` ((5.47) and (5.68));
* `SpinGlasses.exists_fixedPoint_near`: its Gaussian form, with `r*` the number `rStar[q, γ]` of
  (5.67): a fixed point at `β` with `|α r*(γ) - β r*(γ')| ≤ Cρ |α - β|`;
* `SpinGlasses.overlap_sq_le_linear_sqrt_of_cavity_bounds`: the real arithmetic of (5.84)-(5.85);
* `SpinGlasses.overlap_sq_le_of_average_inputs`: the deduction of the overlap inequality from the
  five inputs (site symmetry (5.84), endpoint identity, fundamental theorem of calculus,
  (5.85), Corollary 5.5.3 (5.80)) for abstract real functions `t ↦ ν_t(g)`; it is the common
  core of the smart-path statement below and of the interpolating system
  (`InterpOverlapInequality`);
* `SpinGlasses.exists_overlap_inequality_of_inputs`: the inequality
  `x ≤ C₀/(N+1) + Kc/√(N+1) √x + L a² D x` for `x = ν((R₁₂ - q)²)`, `a = M/(N+1)`, from the
  site-symmetry bound (5.84), the endpoint identity of Lemma 5.2.1, the fundamental theorem of
  calculus along the smart path, the `L²` bound for `(ε₁ε₂ - q)(R⁻₁₂ - q)` and Corollary 5.5.3
  (5.80), all taken as hypotheses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

section FixedPointNear

variable {Z Ξ : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ] {μ : Measure Z} {ν : Measure Ξ}
  {θ : Z × Ξ → ℝ} {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}

/-- If `α D` and `β D` are at most `1/20`, then so is `|α - β| D`. -/
private theorem abs_sub_mul_le_of_mul_le {α β D : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hD : 0 ≤ D)
    (hαD : α * D ≤ 1 / 20) (hβD : β * D ≤ 1 / 20) : |α - β| * D ≤ 1 / 20 := by
  rcases abs_cases (α - β) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

/-- Step of `exists_abs_sub_mul_integral_sq_le`: if two measurable fixed points of `U` at the
parameters `α`, `β` (with `α D, β D ≤ 1/20`) are within `2 ε D` of each other, `ε = |α - β|`, then
their derivatives (5.68) are within `2 ε D` of each other. -/
private theorem abs_integral_deriv_sub_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hu : PairPotential u w w₁ D) (hθ : Measurable θ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαD : α * D ≤ 1 / 20) (hβD : β * D ≤ 1 / 20)
    {γ γ' : ℝ → ℝ} (hγm : Measurable γ) (hγ'm : Measurable γ')
    (hγ'1 : ∀ y, |γ' y| ≤ 1)
    (hγ : ∀ y, γ y = tiltedFieldOperator μ ν θ α u γ y)
    (hγ' : ∀ y, γ' y = tiltedFieldOperator μ ν θ β u γ' y)
    (hdiff : ∀ y, |γ y - γ' y| ≤ 2 * (|α - β| * D)) (y : ℝ) :
    |deriv γ y - deriv γ' y| ≤ 2 * (|α - β| * D) := by
  have hD : 0 ≤ D := hu.D_nonneg
  have hWb : ∀ t x, |(fun t x => w x t) t x| ≤ D := fun t x => hu.abs_partial_le x t
  have hWm : ∀ x, Measurable ((fun t x => w x t) · x) := hu.measurable_partial_snd
  have hd : ∀ {ψ : ℝ → ℝ} {a : ℝ}, Measurable ψ → (∀ x, ψ x = tiltedFieldOperator μ ν θ a u ψ x) →
      deriv ψ y = a * tiltedFieldOperator μ ν θ 1 (fun t x => w x t) ψ y := fun {ψ a} hψ hfix => by
    rw [(hasDerivAt_of_tiltedFieldOperator_fixedPoint_pairPotential hu hθ hψ hfix y).deriv,
      tiltedFieldOperator_def (α := 1), one_mul]
  have hAb : ∀ ψ : ℝ → ℝ, |tiltedFieldOperator μ ν θ 1 (fun t x => w x t) ψ y| ≤ D := fun ψ => by
    simpa using abs_tiltedFieldOperator_le (μ := μ) (ν := ν) (θ := θ) (α := 1) zero_le_one hWb ψ y
  set ε := |α - β| with hε
  have hε0 : 0 ≤ ε := abs_nonneg _
  have hεD : ε * D ≤ 1 / 20 := abs_sub_mul_le_of_mul_le hα hβ hD hαD hβD
  have hδ : |2 * (2 * (ε * D))| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; linarith
  have hexp := Real.abs_exp_sub_one_le hδ
  have hA := abs_tiltedFieldOperator_sub_le (μ := μ) (ν := ν) (θ := θ) (α := 1)
    (u := fun t x => w x t) hθ hWb hWm zero_le_one hγm hγ'm (B := 1)
    (fun t => le_of_abs_le (hγ'1 t)) (δ := 2 * (ε * D)) (fun t => hdiff t) y
  rw [hd hγm hγ, hd hγ'm hγ']
  have h1 := hAb γ
  have h2 := hAb γ'
  generalize tiltedFieldOperator μ ν θ 1 (fun t x => w x t) γ y = A at h1 hA ⊢
  generalize tiltedFieldOperator μ ν θ 1 (fun t x => w x t) γ' y = A' at h2 hA ⊢
  have hE : Real.exp (2 * (2 * (ε * D))) - 1 ≤ 8 * (ε * D) := by
    have := (le_abs_self _).trans hexp
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (2 * (ε * D)))] at this
    linarith
  have hAA : |A - A'| ≤ D * (8 * (ε * D)) := by
    refine hA.trans ?_
    rw [one_mul]; exact mul_le_mul_of_nonneg_left hE hD
  have e : α * A - β * A' = (α - β) * A + β * (A - A') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hβ]
  have t1 : |α - β| * |A| ≤ ε * D := mul_le_mul_of_nonneg_left h1 hε0
  have t2 : β * |A - A'| ≤ β * (D * (8 * (ε * D))) := mul_le_mul_of_nonneg_left hAA hβ
  have t3 : β * (D * (8 * (ε * D))) = 8 * (ε * D) * (β * D) := by ring
  nlinarith [mul_nonneg hε0 hD, mul_nonneg (mul_nonneg hε0 hD) (sub_nonneg.2 hβD)]

/-- **Stability of `α r*` in `α` (from (5.47) and (5.68)), for general laws.**  Let `γ` be a
measurable fixed point of `U` at the parameter `α` for a two-body potential `u`, and let
`β ≥ 0` with `4 e⁴ α D ≤ 1`, `4 e⁴ β D ≤ 1`.  Then there is a measurable fixed point `γ'` at `β`
such that `|α r*(γ) - β r*(γ')| ≤ |α - β|`, where
`r*(γ) = E_z (E_ξ γ'(θ) e^{γ(θ)} / E_ξ e^{γ(θ)})²` (5.67).  The constant `1` does not depend on
the potential, since `α r*` is scale invariant under `(α, D) ↦ (α/s, sD)`. -/
theorem exists_abs_sub_mul_integral_sq_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hu : PairPotential u w w₁ D) (hθ : Measurable θ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαD : 4 * Real.exp 4 * (α * D) ≤ 1) (hβD : 4 * Real.exp 4 * (β * D) ≤ 1)
    {γ : ℝ → ℝ} (hγm : Measurable γ)
    (hγ : ∀ y, γ y = tiltedFieldOperator μ ν θ α u γ y) :
    ∃ γ' : ℝ → ℝ, Measurable γ' ∧ (∀ y, γ' y = tiltedFieldOperator μ ν θ β u γ' y) ∧
      |α * ∫ z, (∫ ξ, deriv γ (θ (z, ξ)) ∂(ν.tilted fun ξ => γ (θ (z, ξ)))) ^ 2 ∂μ -
        β * ∫ z, (∫ ξ, deriv γ' (θ (z, ξ)) ∂(ν.tilted fun ξ => γ' (θ (z, ξ)))) ^ 2 ∂μ| ≤
      |α - β| := by
  have hD : 0 ≤ D := hu.D_nonneg
  have huc : ∀ t, Continuous (u t) := fun t =>
    continuous_iff_continuousAt.2 fun x => (hu.hasDerivAt_snd t x).continuousAt
  have he4 : 5 ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hαD' : α * D ≤ 1 / 20 := by
    have := mul_nonneg hα hD
    nlinarith
  have hβD' : β * D ≤ 1 / 20 := by
    have := mul_nonneg hβ hD
    nlinarith
  obtain ⟨g, hg1, hgfix, -⟩ := exists_tiltedFieldOperator_fixedPoint (μ := μ) (ν := ν) (θ := θ)
    hθ hu.abs_le hu.measurable_fst huc hβ (by linarith)
  have hγ'm : Measurable (g : ℝ → ℝ) := g.continuous.measurable
  have hγ'1 : ∀ y, |(g : ℝ → ℝ) y| ≤ 1 := fun y =>
    (Real.norm_eq_abs _).symm.trans_le ((g.norm_coe_le_norm y).trans hg1)
  have hγ1 : ∀ y, |γ y| ≤ 1 := fun y => by
    rw [hγ y]
    exact (abs_tiltedFieldOperator_le hα hu.abs_le γ y).trans (by linarith)
  refine ⟨g, hγ'm, hgfix, ?_⟩
  have hdiff : ∀ y, |γ y - g y| ≤ 2 * (|α - β| * D) := fun y => by
    have := abs_sub_le_two_mul_of_tiltedFieldOperator_fixedPoint_density (μ := μ) (ν := ν)
      (θ := θ) hθ hu.abs_le hu.measurable_fst hα (by linarith) hγm hγ'm hγ1 hγ'1 hγ hgfix y
    rwa [abs_sub_comm β α] at this
  have hder := abs_integral_deriv_sub_le hu hθ hα hβ hαD' hβD' hγm hγ'm hγ'1 hγ hgfix hdiff
  have hεD := abs_sub_mul_le_of_mul_le hα hβ hD hαD' hβD'
  obtain ⟨ε, hε⟩ : ∃ ε, ε = |α - β| := ⟨_, rfl⟩
  rw [← hε] at hdiff hder hεD ⊢
  have hε0 : 0 ≤ ε := hε ▸ abs_nonneg _
  have hθz : ∀ z, Measurable fun ξ => θ (z, ξ) := fun z => hθ.comp measurable_prodMk_left
  have hdm : ∀ {ψ : ℝ → ℝ}, Measurable ψ → Measurable fun z =>
      ∫ ξ, deriv ψ (θ (z, ξ)) ∂(ν.tilted fun ξ => ψ (θ (z, ξ))) := fun {ψ} hψ =>
    measurable_integral_tilted_dep (e := fun z ξ => ψ (θ (z, ξ)))
      (Y := fun z ξ => deriv ψ (θ (z, ξ))) (hψ.comp hθ) ((measurable_deriv ψ).comp hθ)
  have hbd : ∀ {ψ : ℝ → ℝ} {a : ℝ}, 0 ≤ a → Measurable ψ →
      (∀ y, ψ y = tiltedFieldOperator μ ν θ a u ψ y) → ∀ z,
      |∫ ξ, deriv ψ (θ (z, ξ)) ∂(ν.tilted fun ξ => ψ (θ (z, ξ)))| ≤ a * D :=
    fun {ψ a} ha hψ hfix z =>
    (Real.norm_eq_abs _).symm.trans_le (norm_integral_tilted_le_of_forall_norm_le
      (mul_nonneg ha hD) fun ξ => (Real.norm_eq_abs _).trans_le
        ((abs_deriv_le_of_tiltedFieldOperator_fixedPoint_pairPotential hu hθ hψ hfix _).trans_eq
          (by rw [abs_of_nonneg ha])))
  have hΛ : ∀ z, |(∫ ξ, deriv γ (θ (z, ξ)) ∂(ν.tilted fun ξ => γ (θ (z, ξ)))) -
      ∫ ξ, deriv g (θ (z, ξ)) ∂(ν.tilted fun ξ => g (θ (z, ξ)))| ≤ 3 * (ε * D) := fun z => by
    have hint : ∀ {ψ : ℝ → ℝ} {a : ℝ}, Measurable ψ →
        (∀ y, ψ y = tiltedFieldOperator μ ν θ a u ψ y) → 0 ≤ a →
        Integrable (fun ξ => deriv ψ (θ (z, ξ))) (ν.tilted fun ξ => γ (θ (z, ξ))) :=
      fun {ψ a} hψ hfix ha => Integrable.of_bound
        ((measurable_deriv ψ).comp (hθz z)).aestronglyMeasurable (a * D) (ae_of_all _ fun ξ => by
          rw [Real.norm_eq_abs]
          exact (abs_deriv_le_of_tiltedFieldOperator_fixedPoint_pairPotential hu hθ hψ hfix
            _).trans_eq (by rw [abs_of_nonneg ha]))
    have t1 : |(∫ ξ, deriv γ (θ (z, ξ)) ∂(ν.tilted fun ξ => γ (θ (z, ξ)))) -
        ∫ ξ, deriv g (θ (z, ξ)) ∂(ν.tilted fun ξ => γ (θ (z, ξ)))| ≤ 2 * (ε * D) := by
      rw [← integral_sub (hint hγm hγ hα) (hint hγ'm hgfix hβ)]
      exact (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_forall_norm_le
        (ρ := ν.tilted fun ξ => γ (θ (z, ξ)))
        (Y := fun ξ => deriv γ (θ (z, ξ)) - deriv g (θ (z, ξ))) (by positivity)
        fun ξ => (Real.norm_eq_abs _).trans_le (hder _))
    have t2 : |(∫ ξ, deriv g (θ (z, ξ)) ∂(ν.tilted fun ξ => γ (θ (z, ξ)))) -
        ∫ ξ, deriv g (θ (z, ξ)) ∂(ν.tilted fun ξ => g (θ (z, ξ)))| ≤ 8 * (ε * D) * (β * D) := by
      have h := abs_integral_tilted_sub_integral_tilted_le (ν := ν)
        (hγm.comp (hθz z)) (hγ'm.comp (hθz z))
        (integrable_exp_of_ae_le (hγ'm.comp (hθz z)).aemeasurable
          (ae_of_all _ fun ξ => le_of_abs_le (hγ'1 _)))
        ((measurable_deriv _).comp (hθz z)).aestronglyMeasurable
        (δ := 2 * (ε * D)) (D := β * D) (Y := fun ξ => deriv g (θ (z, ξ)))
        (fun ξ => hdiff _) (fun ξ => (abs_deriv_le_of_tiltedFieldOperator_fixedPoint_pairPotential
          hu hθ hγ'm hgfix _).trans_eq (by rw [abs_of_nonneg hβ]))
      refine h.trans ?_
      have hδ : |2 * (2 * (ε * D))| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]; linarith
      have hexp := (le_abs_self _).trans (Real.abs_exp_sub_one_le hδ)
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (2 * (ε * D)))] at hexp
      nlinarith [mul_nonneg hβ hD]
    have := abs_add_le _ _ |>.trans (add_le_add t1 t2)
    rw [sub_add_sub_cancel] at this
    refine this.trans ?_
    nlinarith [mul_nonneg hε0 hD, mul_nonneg (mul_nonneg hε0 hD) (sub_nonneg.2 hβD')]
  have hsq := abs_integral_sq_sub_integral_sq_le (μ := μ) (hdm hγm).aestronglyMeasurable
    (hdm hγ'm).aestronglyMeasurable (ae_of_all _ (hbd hα hγm hγ))
    (ae_of_all _ (hbd hβ hγ'm hgfix)) (ae_of_all _ hΛ)
  rw [probReal_univ, mul_one] at hsq
  have hr := integral_sq_integral_tilted_le (μ := μ) (ν := ν) (θ := θ) (M := α * D)
    (g := deriv γ) (fun t =>
      (abs_deriv_le_of_tiltedFieldOperator_fixedPoint_pairPotential hu hθ hγm hγ t).trans_eq
        (by rw [abs_of_nonneg hα])) γ
  generalize (∫ z, (∫ ξ, deriv γ (θ (z, ξ)) ∂(ν.tilted fun ξ => γ (θ (z, ξ)))) ^ 2 ∂μ) = r
    at hsq hr ⊢
  generalize (∫ z, (∫ ξ, deriv g (θ (z, ξ)) ∂(ν.tilted fun ξ => g (θ (z, ξ)))) ^ 2 ∂μ) = r'
    at hsq ⊢
  have e : α * r - β * r' = (α - β) * r + β * (r - r') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hβ, ← hε]
  have h1 : ε * |r| ≤ ε * (1 / 400) := by
    refine mul_le_mul_of_nonneg_left ?_ hε0
    rw [abs_of_nonneg hr.1]
    nlinarith [mul_nonneg hα hD]
  have h2 : β * |r - r'| ≤ β * (3 * (ε * D) * (α * D + β * D)) :=
    mul_le_mul_of_nonneg_left hsq hβ
  have h3 : β * (3 * (ε * D) * (α * D + β * D)) ≤ β * (3 * (ε * D) * (1 / 10)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hβ
  nlinarith [mul_nonneg hε0 hD, mul_nonneg (mul_nonneg hε0 hD) (sub_nonneg.2 hβD'),
    mul_nonneg hβ hD]

end FixedPointNear

/-- **Stability of `α r*` in `α` (from (5.47) and (5.68)).**  For a measurable fixed point `γ` of
(5.46) at the parameter `α` for a two-body potential and `β ≥ 0` with `c₁ α D ≤ 1`,
`c₁ β D ≤ 1` (`c₁ = 4 e⁴`), there is a measurable fixed point `γ'` at `β`, and
`|α r*(γ) - β r*(γ')| ≤ Cρ |α - β|` with `r*` the number `rStar[q, γ]` of (5.67).  The proof
bounds `|γ - γ'| ≤ 2 |α - β| D` by (5.47), the difference of the derivatives (5.68) by
`2 |α - β| D`, and then `|r*(γ) - r*(γ')|`; the constant `Cρ = 1` works for every potential.
The overlap `q` is arbitrary. -/
theorem exists_fixedPoint_near :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ {α β q : ℝ}, 0 ≤ α → 0 ≤ β → c₁ * (α * D) ≤ 1 → c₁ * (β * D) ≤ 1 →
      ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      ∃ γ' : ℝ → ℝ, Measurable γ' ∧
        (∀ y, γ' y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
          (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) β u γ' y) ∧
        |α * rStar[q, γ] - β * rStar[q, γ']| ≤ Cρ * |α - β| := by
  refine ⟨4 * Real.exp 4, by positivity, fun hu => ⟨1, zero_le_one, ?_⟩⟩
  intro α β q hα hβ hcα hcβ γ hγm hγ
  obtain ⟨γ', hm, hf, h⟩ := exists_abs_sub_mul_integral_sq_le (μ := gaussianReal 0 1)
    (ν := gaussianReal 0 1) (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) hu (by fun_prop)
    hα hβ hcα hcβ hγm hγ
  exact ⟨γ', hm, hf, by rw [one_mul]; exact h⟩

/-- **The real arithmetic of (5.84)–(5.85).**  With `x = ν((R₁₂ - q)²)`, `S = ν(g²)^{1/2}`,
`g₁ = ν(g)`, `m = N + 1`, `a = M/m`:  from `x ≤ 2/m + g₁` (5.84), the bound
`g₁ ≤ (L a² D √x + Kc/√m + L ρ) S` with `ρ = Cρ/m` (Corollary 5.5.3 integrated along the smart
path) and `S ≤ 2(√x + 1/m)`, one gets
`x ≤ (2 + 2Kc + 2LCρ)/m + (4L + 2Kc + 2LCρ)/√m · √x + 2 L a² D x`. -/
theorem overlap_sq_le_linear_sqrt_of_cavity_bounds {x S g₁ m a D L Kc Cρ : ℝ} (hm : 1 ≤ m)
    (hx : 0 ≤ x)
    (hL : 0 ≤ L) (hKc : 0 ≤ Kc) (hCρ : 0 ≤ Cρ) (ha : 0 ≤ a) (hD : 0 ≤ D)
    (haD : a * D ≤ 1) (ha2 : a ≤ 2) (h₇ : x ≤ 2 / m + g₁)
    (h₉ : g₁ ≤ L * a ^ 2 * D * S * √x + (Kc / √m + L * (Cρ / m)) * S)
    (h₁₀ : S ≤ 2 * (√x + 1 / m)) :
    x ≤ (2 + 2 * Kc + 2 * L * Cρ) / m + (4 * L + 2 * Kc + 2 * L * Cρ) / √m * √x +
      2 * L * a ^ 2 * D * x := by
  obtain ⟨r, hr⟩ : ∃ r, r = √m := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = √x := ⟨_, rfl⟩
  obtain ⟨ι, hι⟩ : ∃ ι, ι = 1 / r := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.2 hm
  have hm0 : 0 < m := by linarith
  have hrm : m = r ^ 2 := by rw [hr, Real.sq_sqrt hm0.le]
  have hxs : x = s ^ 2 := by rw [hs, Real.sq_sqrt hx]
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hι0 : 0 < ι := by rw [hι]; positivity
  have hι1 : ι ≤ 1 := by rw [hι]; exact (div_le_one (by linarith)).2 hr1
  have hm' : 1 / m = ι ^ 2 := by rw [hrm, hι]; ring
  have hKr : Kc / √m = Kc * ι := by rw [← hr, hι]; ring
  have hb0 : 0 ≤ a ^ 2 * D := by positivity
  have hb2 : a ^ 2 * D ≤ 2 := by
    have h0 : 0 ≤ a * D := mul_nonneg ha hD
    nlinarith
  obtain ⟨b, hb⟩ : ∃ b, b = a ^ 2 * D := ⟨_, rfl⟩
  rw [← hb] at hb0 hb2
  have e1 : L * a ^ 2 * D = L * b := by rw [hb]; ring
  have e2 : 2 * L * a ^ 2 * D = 2 * L * b := by rw [hb]; ring
  have e3 : 2 / m = 2 * ι ^ 2 := by rw [div_eq_mul_one_div, hm']
  have e4 : Cρ / m = Cρ * ι ^ 2 := by rw [div_eq_mul_one_div, hm']
  have e5 : ∀ c : ℝ, c / m = c * ι ^ 2 := fun c => by rw [div_eq_mul_one_div, hm']
  have e6 : ∀ c : ℝ, c / √m = c * ι := fun c => by rw [← hr, hι]; ring
  rw [e1, hKr, e4, ← hs] at h₉
  rw [e3] at h₇
  rw [← hs, hm'] at h₁₀
  rw [e2, e5, e6, ← hs, hxs]
  rw [hxs] at h₇
  have hP : 0 ≤ L * b * s + Kc * ι + L * (Cρ * ι ^ 2) := by positivity
  have h1 : g₁ ≤ (L * b * s + Kc * ι + L * (Cρ * ι ^ 2)) * (2 * (s + ι ^ 2)) := by
    refine h₉.trans ?_
    have : L * b * S * s + (Kc * ι + L * (Cρ * ι ^ 2)) * S =
        (L * b * s + Kc * ι + L * (Cρ * ι ^ 2)) * S := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h₁₀ hP
  have key : (2 + 2 * Kc + 2 * L * Cρ) * ι ^ 2 + (4 * L + 2 * Kc + 2 * L * Cρ) * ι * s +
      2 * L * b * s ^ 2 - (2 * ι ^ 2 + (L * b * s + Kc * ι + L * (Cρ * ι ^ 2)) *
        (2 * (s + ι ^ 2))) =
      2 * Kc * ι ^ 2 * (1 - ι) + 2 * L * Cρ * ι ^ 2 * (1 - ι ^ 2) +
        2 * L * ι * s * (2 - b * ι) + 2 * L * Cρ * ι * s * (1 - ι) := by ring
  have hnn : 0 ≤ 2 * Kc * ι ^ 2 * (1 - ι) + 2 * L * Cρ * ι ^ 2 * (1 - ι ^ 2) +
        2 * L * ι * s * (2 - b * ι) + 2 * L * Cρ * ι * s * (1 - ι) := by
    have h1' : 0 ≤ 1 - ι := sub_nonneg.2 hι1
    have h2' : 0 ≤ 1 - ι ^ 2 := sub_nonneg.2 (pow_le_one₀ hι0.le hι1)
    have h3' : 0 ≤ 2 - b * ι := by nlinarith
    positivity
  linarith

/-- **The deduction of the overlap inequality (5.84)–(5.85) from its five inputs, for abstract
replica averages.**  Let `ν_t` be any family of averages (the smart path, the interpolating
system, …) and write `x = ν_1((R₁₂ - q)²)`, `y = ν_1(g²)` and `G t = ν_t(g)` for the observable
`g = (ε₁ε₂ - q)(R⁻₁₂ - q)`, `m = N + 1`, `a = M/m`.  The inputs are

* `h_site` (5.84): `x ≤ 2/m + G 1` (site symmetry);
* `h_zero` (Lemma 5.2.1 at `t = 0`): `G 0 = 0`;
* `h_ftc`: if `|G'| ≤ C` on `(0, 1)` then `|G 1 - G 0| ≤ C` (fundamental theorem of calculus);
* `h_sqrt` (5.85): `y^{1/2} ≤ 2 (x^{1/2} + 1/m)`;
* `h_deriv` (5.80, Corollary 5.5.3 applied to `g`, with tolerance `ρ = Cρ/m`):
  `|G'(t)| ≤ L a² D y^{1/2} x^{1/2} + (Kc/√m + L ρ) y^{1/2}` on `(0, 1)`.

The conclusion is `x ≤ C₀/m + Kc'/√m √x + 2 L a² D x` with `C₀ = 2 + 2 Kc + 2 L Cρ` and
`Kc' = 4 L + 2 Kc + 2 L Cρ`.  The hypotheses `a D ≤ 1`, `a ≤ 2` are those of
`overlap_sq_le_linear_sqrt_of_cavity_bounds`; the book's `D ≥ 1` of (5.5) with `a D ≤ 1` gives `a ≤ 1`. -/
theorem overlap_sq_le_of_average_inputs {x y m a D L Kc Cρ : ℝ} {G : ℝ → ℝ} (hm : 1 ≤ m)
    (hx : 0 ≤ x) (hL : 0 ≤ L) (hKc : 0 ≤ Kc) (hCρ : 0 ≤ Cρ) (ha : 0 ≤ a) (hD : 0 ≤ D)
    (haD : a * D ≤ 1) (ha2 : a ≤ 2) (h_site : x ≤ 2 / m + G 1) (h_zero : G 0 = 0)
    (h_ftc : ∀ {C : ℝ}, (∀ t ∈ Set.Ioo (0 : ℝ) 1, |deriv G t| ≤ C) → |G 1 - G 0| ≤ C)
    (h_sqrt : √y ≤ 2 * (√x + 1 / m))
    (h_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |deriv G t| ≤
      L * a ^ 2 * D * √y * √x + (Kc / √m + L * (Cρ / m)) * √y) :
    x ≤ (2 + 2 * Kc + 2 * L * Cρ) / m + (4 * L + 2 * Kc + 2 * L * Cρ) / √m * √x +
      2 * L * a ^ 2 * D * x := by
  have hftc := h_ftc h_deriv
  rw [h_zero, sub_zero] at hftc
  exact overlap_sq_le_linear_sqrt_of_cavity_bounds hm hx hL hKc hCρ ha hD haD ha2 h_site
    ((le_abs_self _).trans hftc) h_sqrt

/-- **The inequality behind (5.83) (the content of (5.84)-(5.85)), from its inputs.**  With
`x = ν((R₁₂ - q)²)` at the end `t = 1` of the smart path and `a = M/(N+1)`,
`x ≤ C₀/(N+1) + Kc/√(N+1) √x + L a² D x` for the solution of (5.46), (5.82) with `v = r` and
`|v - α r*| ≤ Cρ/(N+1)`.  The five inputs are

* `h_site` (5.84): `x ≤ 2/(N+1) + ν(g)`, `g = (ε₁ε₂ - q)(R⁻₁₂ - q)` (site symmetry);
* `h_zero` (Lemma 5.2.1 at `t = 0`): `ν₀(g) = 0` when `q = E tanh²(z √v)`;
* `h_ftc`: if `|ν_s'(f)| ≤ C` on `(0, 1)` then `|ν₁(f) - ν₀(f)| ≤ C`;
* `h_sqrt`: `ν(g²)^{1/2} ≤ 2 (√x + 1/(N+1))`;
* `h_deriv`: Corollary 5.5.3 (5.80).

The constants are `c₀ = max c₀' 1`, `L = 2 L'`, `C₀ = 2 + 2 Kc' + 2 L' Cρ` and
`Kc = 4 L' + 2 Kc' + 2 L' Cρ`, where `c₀'`, `L'`, `Kc'` come from (5.80). -/
theorem exists_overlap_inequality_of_inputs
    (h_site : ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D → (∀ x y, u x y = u y x) →
      ∀ (N M : ℕ) (v : ℝ≥0) (q : ℝ), q ∈ Set.Icc (0 : ℝ) 1 →
      𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
          smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v] ≤
        2 / ((N : ℝ) + 1) +
          𝔼ᴿ⟨gObs[N, (fun r => (σ r).1), q]⟩[ω, σ; Fin 2,
            pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
            smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v])
    (h_zero : ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      ∀ (N M : ℕ) (v : ℝ≥0) (q : ℝ),
      q = ∫ z, Real.tanh (z * √(v : ℝ)) ^ 2 ∂gaussianReal 0 1 →
      𝔼ᴿ⟨gObs[N, (fun r => (σ r).1), q]⟩[ω, σ; Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 0,
        smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v] = 0)
    (h_ftc : ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      ∀ (N M : ℕ) (v : ℝ≥0) (f : (Fin 2 → PerceptronSpin N) → ℝ) {C : ℝ},
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        |deriv (fun s => 𝔼ᴿ⟨f (fun r => (σ r).1)⟩[ω, σ; Fin 2,
            pairFieldEnergy (1 / ((N : ℝ) + 1)) u, s,
            smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v]) t| ≤ C) →
      |𝔼ᴿ⟨f (fun r => (σ r).1)⟩[ω, σ; Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
          smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v] -
        𝔼ᴿ⟨f (fun r => (σ r).1)⟩[ω, σ; Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 0,
          smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v]| ≤ C)
    (h_sqrt : ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      ∀ (N M : ℕ) (v : ℝ≥0) (q : ℝ), q ∈ Set.Icc (0 : ℝ) 1 → ∀ s : ℝ,
      √(𝔼ᴿ⟨gObs[N, (fun r => (σ r).1), q] ^ 2⟩[ω, σ; Fin 2,
          pairFieldEnergy (1 / ((N : ℝ) + 1)) u, s,
          smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v]) ≤
        2 * (√(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, s,
            smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v]) + 1 / ((N : ℝ) + 1)))
    (h_deriv :
      ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
        PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
        ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {J K : Finset (Fin M)},
        J = {k₀, k₁, k₂} → K = Jᶜ → k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → ∀ (v : ℝ≥0) {α ρ : ℝ},
        α = K.card / ((N : ℝ) + 1) → 0 ≤ ρ → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
        1 ≤ D → (v : ℝ) ≤ 1 → ∀ {t q : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
        q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ}, Measurable γ →
        (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
          (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
        |(v : ℝ) - α * rStar[q, γ]| ≤ ρ → ∀ f : (Fin 2 → PerceptronSpin N) → ℝ,
        |deriv (fun s => 𝔼ᴿ⟨f (fun r => (σ r).1)⟩[ω, σ; Fin 2,
            pairFieldEnergy (1 / ((N : ℝ) + 1)) u, s,
            smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v]) t| ≤
          L * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 * D *
            √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
              smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
                gaussianReal 0 1) v]) *
            √(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
              smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
                gaussianReal 0 1) v]) +
          (Kc / √((N : ℝ) + 1) + L * ρ) *
            √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
              smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
                gaussianReal 0 1) v])) :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → ∀ Cρ : ℝ, 0 ≤ Cρ →
      ∃ C0 Kc : ℝ, 0 ≤ C0 ∧ 0 ≤ Kc ∧ ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {J K : Finset (Fin M)},
      J = {k₀, k₁, k₂} → K = Jᶜ → k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → ∀ (v : ℝ≥0) {α : ℝ},
      α = K.card / ((N : ℝ) + 1) → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      1 ≤ D → (v : ℝ) ≤ 1 → ∀ {q : ℝ}, q ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      q = (∫ z, Real.tanh (z * √(v : ℝ)) ^ 2 ∂gaussianReal 0 1) →
      |(v : ℝ) - α * rStar[q, γ]| ≤ Cρ / ((N : ℝ) + 1) →
      𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
          smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v] ≤
        C0 / ((N : ℝ) + 1) +
          Kc / √((N : ℝ) + 1) *
            √(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
              smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
                gaussianReal 0 1) v]) +
          L * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 * D *
            𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
              smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
                gaussianReal 0 1) v] := by
  obtain ⟨c₀, L, hc₀, hL, H⟩ := h_deriv
  refine ⟨max c₀ 1, 2 * L, lt_of_lt_of_le hc₀ (le_max_left _ _), by positivity, ?_⟩
  intro u w w₁ w₂ w₁₁ w₁₂ w₂₂ D hu hsymm Cρ hCρ
  have hP := hu.toPairPotential
  have hD : 0 ≤ D := hP.D_nonneg
  obtain ⟨Kc, hKc, H'⟩ := H hu hsymm
  refine ⟨2 + 2 * Kc + 2 * L * Cρ, 4 * L + 2 * Kc + 2 * L * Cρ, by positivity, by positivity, ?_⟩
  intro N M k₀ k₁ k₂ J K hJ hK h01 h02 h12 v α hα hc hD1 hv1 q hq γ hγm hγ hqt hρ
  have hm1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have ha0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) := by positivity
  have haD0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) * D := mul_nonneg ha0 hD
  have hc' : c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) haD0).trans hc
  have haD : (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (le_max_right c₀ 1) haD0
    linarith
  have hM : (M : ℝ) / ((N : ℝ) + 1) ≤ 2 :=
    ((le_mul_of_one_le_right ha0 hD1).trans haD).trans one_le_two
  have hρ0 : 0 ≤ Cρ / ((N : ℝ) + 1) := by positivity
  have hder := fun t (ht : t ∈ Set.Ioo (0 : ℝ) 1) =>
    H' hJ hK h01 h02 h12 v hα hρ0 hc' hD1 hv1 ht hq hγm hγ hρ (fun s => gObs[N, s, q])
  have hx0 : 0 ≤ 𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
      smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
        gaussianReal 0 1) v] :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  exact overlap_sq_le_of_average_inputs
    (G := fun s => 𝔼ᴿ⟨gObs[N, (fun r => (σ r).1), q]⟩[ω, σ; Fin 2,
      pairFieldEnergy (1 / ((N : ℝ) + 1)) u, s,
      smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
        gaussianReal 0 1) v])
    hm1 hx0 hL hKc hCρ ha0 hD haD hM (h_site hP hsymm N M v q hq) (h_zero hP N M v q hqt)
    (fun {_} hC => h_ftc hP N M v (fun s => gObs[N, s, q]) hC) (h_sqrt hP N M v q hq 1) hder

end SpinGlasses
