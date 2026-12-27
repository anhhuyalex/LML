/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.UniformOn
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# The tail of a weighted sum of independent uniform signs

For independent uniform signs `ε i` and real weights `y i`, the sum `∑ i ∈ S, ε i y i` is at least
`s ≥ 0` with probability at most `exp (-s² / (2 ∑ i ∈ S, y i²))`. The signs are random variables on
any probability space, with the law `TauCeti.Probability.rademacherMeasure`. The coordinates of a
uniform point of the discrete cube `κ → ℤˣ` are an example.

## Main results

* `ProbabilityTheory.measurePreserving_coe_uniformOn_rademacherMeasure`,
  `ProbabilityTheory.bernoulliMeasure_one_neg_one_half`: the uniform law on `ℤˣ`, the law
  `rademacherMeasure` on `ℝ` and the Bernoulli law with the parameter `1 / 2` agree.
* `ProbabilityTheory.iIndepFun.mgf_sum_mul_of_hasLaw_rademacherMeasure`: the exponential moments.
* `ProbabilityTheory.iIndepFun.measureReal_le_sum_mul_le_exp_of_hasLaw_rademacherMeasure`: the
  Chernoff bound.
* `ProbabilityTheory.iIndepFun.measureReal_le_sum_mul_le_of_hasLaw_rademacherMeasure`,
  `ProbabilityTheory.iIndepFun.measureReal_le_abs_sum_mul_le_of_hasLaw_rademacherMeasure`:
  Hoeffding's bound for one tail and for both tails.
* `ProbabilityTheory.measureReal_uniformOn_le_sum_units_mul_le_exp`,
  `ProbabilityTheory.measureReal_uniformOn_le_sum_units_mul_le`: the bounds on the discrete cube.
* `ProbabilityTheory.exists_lt_one_forall_measureReal_uniformOn_le_sum_units_mul_le`: every rate
  below `log 2` for a level below `1`, for signs `y i`.

Tau Ceti has Hoeffding's bound as a count of points of the cube, in
`TauCeti.Probability.card_filter_le_sum_mul_units_le`. It follows from the bound in this file. The
Chernoff bound with the hyperbolic cosines is sharper.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, 1963.
-/

@[expose] public section

open MeasureTheory Filter Topology TauCeti.Probability

namespace ProbabilityTheory

section IndependentSigns

variable {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : κ → Ω → ℝ} {S : Finset κ}

/-- **The exponential moments of a weighted sum of independent uniform signs.** -/
theorem iIndepFun.mgf_sum_mul_of_hasLaw_rademacherMeasure (hind : iIndepFun ε P)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure P) (S : Finset κ) (y : κ → ℝ) (l : ℝ) :
    mgf (fun ω => ∑ i ∈ S, ε i ω * y i) P l = ∏ i ∈ S, Real.cosh (l * y i) := by
  have h := (hind.comp (fun i x => x * y i) fun i => by fun_prop).mgf_sum₀ (t := l)
    (fun i => (hε i).aemeasurable.mul_const (y i)) S
  have h1 (i : κ) : mgf ((fun x => x * y i) ∘ ε i) P l = Real.cosh (l * y i) := by
    rw [← mgf_id_rademacherMeasure, ← (hε i).map_eq, mgf]
    rw [mgf, integral_map (hε i).aemeasurable (by fun_prop)]
    simp only [Function.comp_apply, id, mul_assoc, mul_comm (y i)]
  simp only [h1] at h
  rw [← h]
  congr 1
  ext ω
  simp

/-- **The Chernoff bound for a weighted sum of independent uniform signs:** for `l ≥ 0` the sum is
at least `s` with probability at most `exp (-l s + ∑ i, log cosh (l y i))`. -/
theorem iIndepFun.measureReal_le_sum_mul_le_exp_of_hasLaw_rademacherMeasure (hind : iIndepFun ε P)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure P) (S : Finset κ) (y : κ → ℝ) (s : ℝ) {l : ℝ}
    (hl : 0 ≤ l) :
    P.real {ω | s ≤ ∑ i ∈ S, ε i ω * y i} ≤
      Real.exp (-l * s + ∑ i ∈ S, Real.log (Real.cosh (l * y i))) := by
  have := hind.isProbabilityMeasure
  have h := hind.mgf_sum_mul_of_hasLaw_rademacherMeasure hε S y l
  have hpos : 0 < ∏ i ∈ S, Real.cosh (l * y i) := Finset.prod_pos fun i _ => Real.cosh_pos _
  refine (measure_ge_le_exp_mul_mgf s hl
    (.of_integral_ne_zero (h.symm ▸ hpos.ne' : mgf _ P l ≠ 0))).trans_eq ?_
  rw [h, Real.exp_add, Real.exp_sum]
  simp only [Real.exp_log (Real.cosh_pos _)]

/-- **Hoeffding's bound for a weighted sum of independent uniform signs.** The bound holds for every
positive number `v ≥ ∑ i, y i²`, so that `v` may be chosen positive if all weights are zero. -/
theorem iIndepFun.measureReal_le_sum_mul_le_of_hasLaw_rademacherMeasure (hind : iIndepFun ε P)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure P) {y : κ → ℝ} {s v : ℝ} (hs : 0 ≤ s) (hv : 0 < v)
    (hyv : ∑ i ∈ S, y i ^ 2 ≤ v) :
    P.real {ω | s ≤ ∑ i ∈ S, ε i ω * y i} ≤ Real.exp (-s ^ 2 / (2 * v)) := by
  refine (hind.measureReal_le_sum_mul_le_exp_of_hasLaw_rademacherMeasure hε S y s
    (div_nonneg hs hv.le)).trans ?_
  have hle : ∑ i ∈ S, Real.log (Real.cosh (s / v * y i)) ≤ (s / v) ^ 2 / 2 * v :=
    calc ∑ i ∈ S, Real.log (Real.cosh (s / v * y i))
        ≤ ∑ i ∈ S, (s / v) ^ 2 / 2 * y i ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [Real.log_le_iff_le_exp (Real.cosh_pos _)]
          exact (Real.cosh_le_exp_half_sq _).trans_eq (by ring_nf)
      _ = (s / v) ^ 2 / 2 * ∑ i ∈ S, y i ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hyv (by positivity)
  refine Real.exp_le_exp.2 ((add_le_add_right hle _).trans_eq ?_)
  field_simp
  ring

/-- **Hoeffding's bound for the absolute value of a weighted sum of independent uniform signs.** -/
theorem iIndepFun.measureReal_le_abs_sum_mul_le_of_hasLaw_rademacherMeasure
    (hind : iIndepFun ε P) (hε : ∀ i, HasLaw (ε i) rademacherMeasure P) {y : κ → ℝ} {s v : ℝ}
    (hs : 0 ≤ s) (hv : 0 < v) (hyv : ∑ i ∈ S, y i ^ 2 ≤ v) :
    P.real {ω | s ≤ |∑ i ∈ S, ε i ω * y i|} ≤ 2 * Real.exp (-s ^ 2 / (2 * v)) := by
  have := hind.isProbabilityMeasure
  have h1 := hind.measureReal_le_sum_mul_le_of_hasLaw_rademacherMeasure hε hs hv hyv
  have h2 := hind.measureReal_le_sum_mul_le_of_hasLaw_rademacherMeasure hε (y := fun i => -y i) hs
    hv (by simpa only [neg_sq] using hyv)
  refine (measureReal_mono fun ω hω => ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h1 h2).trans_eq (two_mul _).symm))
  simpa [le_abs] using hω

end IndependentSigns

section Cube

/-- The Bernoulli law on `ℤˣ` with the parameter `1 / 2` is the uniform law. -/
theorem bernoulliMeasure_one_neg_one_half :
    Ber((1 : ℤˣ), -1, ⟨1 / 2, by norm_num, by norm_num⟩) = uniformOn Set.univ := by
  have hsum : uniformOn (Set.univ : Set ℤˣ) = (2 : ENNReal)⁻¹ • Measure.dirac (1 : ℤˣ) +
      (2 : ENNReal)⁻¹ • Measure.dirac (-1) := by
    rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      Measure.uniformOfFinset, UnitsInt.univ]
    simp [Finset.sum_pair (show (1 : ℤˣ) ≠ -1 by decide)]
  have h {p : unitInterval} (hp : (p : ℝ) = 1 / 2) :
      (unitInterval.toNNReal p : ENNReal) = 2⁻¹ := by
    rw [show unitInterval.toNNReal p = (2 : NNReal)⁻¹ from NNReal.eq (by simpa using hp)]
    simp
  simp only [hsum, bernoulliMeasure_def, ENNReal.smul_def]
  rw [h rfl, h (by norm_num [unitInterval.symm])]

/-- A uniform element of `ℤˣ`, as a real number, has the Rademacher law. -/
theorem measurePreserving_coe_uniformOn_rademacherMeasure :
    MeasurePreserving (fun u : ℤˣ => ((u : ℤ) : ℝ)) (uniformOn Set.univ) rademacherMeasure := by
  refine ⟨.of_discrete, ?_⟩
  rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  simp only [Measure.uniformOfFinset, Measure.map_finset_sum Measurable.of_discrete.aemeasurable,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable, Measure.map_dirac' .of_discrete]
  ext s
  simp [UnitsInt.univ, rademacherMeasure_eq, add_comm, ENNReal.smul_def]

variable {κ : Type*} [Fintype κ]

/-- The coordinates of a uniform point of the discrete cube are independent uniform signs: the
uniform law on the cube is mapped to the product of Rademacher laws. -/
theorem measurePreserving_coe_uniformOn_pi_rademacherMeasure :
    MeasurePreserving (fun (δ : κ → ℤˣ) i => ((δ i : ℤ) : ℝ)) (uniformOn Set.univ)
      (Measure.pi fun _ : κ => rademacherMeasure) := by
  rw [uniformOn_univ_pi]
  exact measurePreserving_pi (f := fun _ (u : ℤˣ) => ((u : ℤ) : ℝ)) _ _ fun _ =>
    measurePreserving_coe_uniformOn_rademacherMeasure

omit [Fintype κ] in
/-- The coordinates of a uniform point of the discrete cube are independent. -/
theorem iIndepFun_coe_uniformOn_units [Finite κ] :
    iIndepFun (fun i (δ : κ → ℤˣ) => ((δ i : ℤ) : ℝ)) (uniformOn (Set.univ : Set (κ → ℤˣ))) := by
  have := Fintype.ofFinite κ
  rw [uniformOn_univ_pi]
  exact iIndepFun_pi (X := fun _ (u : ℤˣ) => ((u : ℤ) : ℝ)) fun _ => by fun_prop

omit [Fintype κ] in
/-- A coordinate of a uniform point of the discrete cube is a uniform sign. -/
theorem hasLaw_coe_uniformOn_units [Finite κ] (i : κ) :
    HasLaw (fun δ : κ → ℤˣ => ((δ i : ℤ) : ℝ)) rademacherMeasure (uniformOn Set.univ) :=
  have := Fintype.ofFinite κ
  let h := (measurePreserving_eval (fun _ : κ => rademacherMeasure) i).comp
    measurePreserving_coe_uniformOn_pi_rademacherMeasure
  ⟨h.measurable.aemeasurable, h.map_eq⟩

/-- **The Chernoff bound for a weighted sum of the coordinates of a uniform point of the cube.** -/
theorem measureReal_uniformOn_le_sum_units_mul_le_exp (y : κ → ℝ) (s : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    (uniformOn (Set.univ : Set (κ → ℤˣ))).real {δ | s ≤ ∑ i, ((δ i : ℤ) : ℝ) * y i} ≤
      Real.exp (-l * s + ∑ i, Real.log (Real.cosh (l * y i))) :=
  iIndepFun_coe_uniformOn_units.measureReal_le_sum_mul_le_exp_of_hasLaw_rademacherMeasure
    hasLaw_coe_uniformOn_units _ y s hl

/-- **The tail of a weighted sum of the coordinates of a uniform point of the cube.** -/
theorem measureReal_uniformOn_le_sum_units_mul_le (y : κ → ℝ) {s v : ℝ} (hs : 0 ≤ s) (hv : 0 < v)
    (hyv : ∑ i, y i ^ 2 ≤ v) :
    (uniformOn (Set.univ : Set (κ → ℤˣ))).real {δ | s ≤ ∑ i, ((δ i : ℤ) : ℝ) * y i} ≤
      Real.exp (-s ^ 2 / (2 * v)) :=
  iIndepFun_coe_uniformOn_units.measureReal_le_sum_mul_le_of_hasLaw_rademacherMeasure
    hasLaw_coe_uniformOn_units hs hv hyv

end Cube

/-- **Exponential rates below `log 2`.** For `0 ≤ κ < log 2` there is a level `c < 1` such that for
any signs `y i = ±1` the mean of `δ i y i` over `n` coordinates is at least `c` with probability at
most `exp (-κ n)`. The rate `log 2` belongs to the level `1`, which is reached at one point only. -/
theorem exists_lt_one_forall_measureReal_uniformOn_le_sum_units_mul_le {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ < Real.log 2) : ∃ c ∈ Set.Ico (0 : ℝ) 1, ∀ (ι : Type*) [Fintype ι] (y : ι → ℝ),
      (∀ i, |y i| = 1) → (uniformOn (Set.univ : Set (ι → ℤˣ))).real
        {δ | c * Fintype.card ι ≤ ∑ i, ((δ i : ℤ) : ℝ) * y i} ≤
          Real.exp (-(κ * Fintype.card ι)) := by
  -- the numbers `exp (-l) * cosh l` converge to `1 / 2`
  have h : Tendsto (fun l : ℝ => (1 + Real.exp (-(2 * l))) / 2) atTop (𝓝 ((1 + 0) / 2)) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop two_pos)).const_add 1).div_const 2
  have hκ' : (1 + 0) / 2 < Real.exp (-κ) := by
    rw [add_zero, one_div, ← Real.exp_log two_pos, ← Real.exp_neg]
    exact Real.exp_lt_exp.2 (neg_lt_neg hκ)
  obtain ⟨l, hl, hl0⟩ := ((h.eventually_lt_const hκ').and (eventually_gt_atTop 0)).exists
  have hlog : κ + Real.log (Real.cosh l) < l := by
    have e : Real.cosh l = Real.exp l * ((1 + Real.exp (-(2 * l))) / 2) := by
      rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add]
      ring_nf
    have := Real.log_lt_log (by positivity) hl
    rw [Real.log_exp] at this
    rw [e, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    linarith
  refine ⟨(κ + Real.log (Real.cosh l)) / l, ⟨div_nonneg (add_nonneg hκ0
    (Real.log_nonneg (Real.one_le_cosh l))) hl0.le, (div_lt_one hl0).2 hlog⟩, fun ι _ y hy => ?_⟩
  refine (measureReal_uniformOn_le_sum_units_mul_le_exp y _ hl0.le).trans_eq ?_
  have hc (i : ι) : Real.cosh (l * y i) = Real.cosh l := by
    rw [← Real.cosh_abs, abs_mul, hy i]
    rw [mul_one, Real.cosh_abs]
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  field_simp
  ring

end ProbabilityTheory
