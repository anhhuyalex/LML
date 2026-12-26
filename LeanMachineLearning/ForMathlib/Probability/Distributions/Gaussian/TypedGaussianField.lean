/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IndependentCoordinates
public import LeanMachineLearning.ForMathlib.Probability.Independence.Basic
public import LeanMachineLearning.ForMathlib.Probability.Independence.IntegralIndepFun
public import TauCeti.Probability.Independence.Pi

/-!
# Gaussian fields with an independent random type

A pattern of a perceptron with random activation functions is a random point `x` that gives a type
`θ x` and a field `g s x` for every configuration `s`. The fields form a centred Gaussian process
with a given covariance, and the type is independent of the whole process. The structure
`ProbabilityTheory.IsTypedGaussianField` collects these properties. A typical example is the space
of pairs `x = (θ, y)` of a type and a standard Gaussian vector, with linear forms `g s x = a s ⬝ y`.
In another example `y` is a Gaussian vector, the type is the value of one linear form of `y`, and
the fields are the parts of other linear forms that are orthogonal to it.

For finitely many independent patterns, the fields of all patterns form a Gaussian process in which
different patterns are independent, and the types are independent of all fields. So a mean over the
patterns is an iterated mean over the types and over the fields.

## Main declarations

* `ProbabilityTheory.IsGaussianProcess.comp_eval_pi`: independent copies of a Gaussian process.
* `ProbabilityTheory.IsTypedGaussianField`: the structure.
* `ProbabilityTheory.IsTypedGaussianField.integral_pi_mul_eq`: the covariance of the fields of
  independent patterns.
* `ProbabilityTheory.IsTypedGaussianField.integral_pi_eq_integral_integral`: the mean over the
  patterns as an iterated mean over the types and the fields.
* `ProbabilityTheory.IsTypedGaussianField.integral_integral_pi_eq_integral_prod`: the same with
  another independent random variable.
* `ProbabilityTheory.isTypedGaussianField_prod`: a type and an independent Gaussian process.
* `ProbabilityTheory.isTypedGaussianField_const`: a Gaussian process with a constant type.
-/

@[expose] public section

open MeasureTheory Function

namespace ProbabilityTheory

variable {X S Θ ι : Type*} [MeasurableSpace X] [MeasurableSpace Θ] [Fintype ι]

/-- A Gaussian process, composed with a measure preserving map, is a Gaussian process. -/
theorem IsGaussianProcess.comp_measurePreserving {Ω Ω' T E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [MeasurableSpace E]
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] {Z : T → Ω → E} (hZ : IsGaussianProcess Z P)
    {φ : Ω' → Ω} (hφ : MeasurePreserving φ P' P) :
    IsGaussianProcess (fun t ω => Z t (φ ω)) P' := by
  refine ⟨fun I => ?_⟩
  have h := hZ.hasGaussianLaw I
  have hm : AEMeasurable (fun ω => I.restrict fun t => Z t ω) (P'.map φ) :=
    hφ.map_eq.symm ▸ h.aemeasurable
  refine ⟨hm.comp_measurable hφ.measurable, ?_⟩
  have hc := AEMeasurable.map_map_of_aemeasurable hm hφ.measurable.aemeasurable
  rw [hφ.map_eq] at hc
  exact hc ▸ h.isGaussian_map

/-- **Independent copies of a Gaussian process.** If `g` is a Gaussian process on `S`, then the
fields `g s (x i)` of independent points `x i`, `i ∈ ι`, are a Gaussian process on `S × ι`. -/
theorem IsGaussianProcess.comp_eval_pi {κ : Measure X} {g : S → X → ℝ}
    (hg : IsGaussianProcess g κ) :
    IsGaussianProcess (fun (p : S × ι) (x : ι → X) => g p.1 (x p.2)) (Measure.pi fun _ => κ) := by
  classical
  have := hg.isProbabilityMeasure
  refine ⟨fun I => ?_⟩
  -- the values of the process at the finitely many points that occur in `I`
  let J : Finset S := I.image Prod.fst
  have hJ : HasGaussianLaw (fun x => J.restrict fun s => g s x) κ := hg.hasGaussianLaw J
  have hX : IsGaussianProcess (fun (i : ι) (x : ι → X) => J.restrict fun s => g s (x i))
      (Measure.pi fun _ => κ) :=
    isGaussianProcess_of_iIndepFun (iIndepFun_pi fun _ => hJ.aemeasurable) fun i =>
      (IsGaussianProcess.comp_measurePreserving (T := Unit) (Z := fun _ => _)
        (isGaussianProcess_of_iIndepFun (α := Unit) (iIndepFun.of_subsingleton) fun _ => hJ)
        (measurePreserving_eval (fun _ : ι => κ) i)).hasGaussianLaw_eval ()
  have h := (hX.sum_clm_comp (I := Unit) (fun (p : S × ι) _ => if hp : p.1 ∈ J then
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) ⟨p.1, hp⟩ else 0)
      fun p _ => p.2).hasGaussianLaw I
  convert h using 1
  ext x p
  have hp : p.val.1 ∈ J := Finset.mem_image_of_mem _ p.property
  simp [hp]

/-- **A Gaussian field with an independent random type.** A point `x` with the law `κ` gives the
type `θ x` with the law `ν` and the field `g s x`, `s ∈ S`. The field is a centred Gaussian process
with the covariance `q`, and the type is independent of it. -/
structure IsTypedGaussianField (κ : Measure X) (ν : Measure Θ) (θ : X → Θ) (g : S → X → ℝ)
    (q : S → S → ℝ) : Prop where
  /-- The type is a measurable function of the point. -/
  measurable_type : Measurable θ
  /-- The law of the type is `ν`. -/
  map_type : κ.map θ = ν
  /-- The fields are measurable functions of the point. -/
  measurable_field (s : S) : Measurable (g s)
  /-- The fields form a Gaussian process. -/
  isGaussianProcess : IsGaussianProcess g κ
  /-- The fields are centred. -/
  integral_eq_zero (s : S) : ∫ x, g s x ∂κ = 0
  /-- The covariance of the fields is `q`. -/
  integral_mul_eq (s s' : S) : ∫ x, g s x * g s' x ∂κ = q s s'
  /-- The type is independent of the process. -/
  indepFun : IndepFun θ (fun x s => g s x) κ

namespace IsTypedGaussianField

variable {κ : Measure X} {ν : Measure Θ} {θ : X → Θ} {g : S → X → ℝ} {q : S → S → ℝ}

theorem isProbabilityMeasure (h : IsTypedGaussianField κ ν θ g q) : IsProbabilityMeasure κ :=
  h.isGaussianProcess.isProbabilityMeasure

theorem isProbabilityMeasure_type (h : IsTypedGaussianField κ ν θ g q) :
    IsProbabilityMeasure ν := by
  have := h.isProbabilityMeasure
  exact h.map_type ▸
    (Measure.isProbabilityMeasure_map_iff h.measurable_type.aemeasurable).2 inferInstance

/-- The covariance is at most `1` in absolute value if all variances are `1`. -/
theorem abs_covariance_le_one (h : IsTypedGaussianField κ ν θ g q) (hq : ∀ s, q s s = 1)
    (s s' : S) : |q s s'| ≤ 1 := by
  have hm (s : S) := (h.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have h1 (s : S) : ∫ x, g s x ^ 2 ∂κ = 1 := by simp only [sq, h.integral_mul_eq, hq]
  rw [← h.integral_mul_eq]
  refine abs_integral_le_integral_abs.trans <| (integral_mono
    ((hm s).integrable_mul (hm s')).abs (((hm s).integrable_sq.add (hm s').integrable_sq).const_mul
      (1 / 2)) fun x => ?_).trans_eq (b := ∫ x, 1 / 2 * (g s x ^ 2 + g s' x ^ 2) ∂κ) ?_
  · have := two_mul_le_add_sq |g s x| |g s' x|
    simp only [sq_abs] at this
    simp only [Pi.mul_apply, Pi.add_apply, abs_mul]
    linarith
  · rw [integral_const_mul, integral_add (hm s).integrable_sq (hm s').integrable_sq, h1, h1]
    norm_num

/-- The restriction of the fields to the configurations `e s`. -/
theorem comp_right (h : IsTypedGaussianField κ ν θ g q) {S' : Type*} (e : S' → S) :
    IsTypedGaussianField κ ν θ (fun s => g (e s)) fun s s' => q (e s) (e s') where
  measurable_type := h.measurable_type
  map_type := h.map_type
  measurable_field s := h.measurable_field _
  isGaussianProcess := h.isGaussianProcess.comp_right e
  integral_eq_zero s := h.integral_eq_zero _
  integral_mul_eq s s' := h.integral_mul_eq _ _
  indepFun := h.indepFun.comp (φ := id) (ψ := fun (y : S → ℝ) s => y (e s)) measurable_id
    (by fun_prop)

/-- The fields of independent patterns are centred. -/
theorem integral_pi_eq_zero (h : IsTypedGaussianField κ ν θ g q) (s : S) (i : ι) :
    ∫ x, g s (x i) ∂(Measure.pi fun _ : ι => κ) = 0 := by
  have := h.isProbabilityMeasure
  exact (integral_comp_eval (μ := fun _ : ι => κ) (i := i)
    (h.measurable_field s).aestronglyMeasurable).trans (h.integral_eq_zero s)

/-- The covariance of the fields of independent patterns: the covariance `q` for the same pattern,
and `0` for distinct patterns. -/
theorem integral_pi_mul_eq [DecidableEq ι] (h : IsTypedGaussianField κ ν θ g q) (s s' : S)
    (i j : ι) : ∫ x, g s (x i) * g s' (x j) ∂(Measure.pi fun _ : ι => κ) =
      if i = j then q s s' else 0 := by
  have := h.isProbabilityMeasure
  split_ifs with hij
  · subst hij
    exact (integral_comp_eval (μ := fun _ : ι => κ) (i := i) (f := fun x => g s x * g s' x)
      ((h.measurable_field s).mul (h.measurable_field s')).aestronglyMeasurable).trans
        (h.integral_mul_eq s s')
  · have hind := ((iIndepFun_pi (μ := fun _ : ι => κ) (X := fun _ => id)
      fun _ => aemeasurable_id).indepFun hij).comp (h.measurable_field s) (h.measurable_field s')
    refine (hind.integral_fun_mul_eq_mul_integral ?_ ?_).trans ?_
    · exact ((h.measurable_field s).comp (measurable_pi_apply i)).aestronglyMeasurable
    · exact ((h.measurable_field s').comp (measurable_pi_apply j)).aestronglyMeasurable
    · exact mul_eq_zero_of_left (h.integral_pi_eq_zero s i) _

/-- **The mean over independent patterns** of a bounded function of their types and of their fields
is an iterated mean, over the types and over the fields. -/
theorem integral_pi_eq_integral_integral (h : IsTypedGaussianField κ ν θ g q) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : (ι → Θ) → (ι → S → ℝ) → E}
    (hH : StronglyMeasurable (uncurry H)) {C : ℝ} (hC : ∀ t y, ‖H t y‖ ≤ C) :
    ∫ x, H (fun i => θ (x i)) (fun i s => g s (x i)) ∂(Measure.pi fun _ : ι => κ) =
      ∫ t, ∫ x, H t (fun i s => g s (x i)) ∂(Measure.pi fun _ : ι => κ)
        ∂(Measure.pi fun _ : ι => ν) := by
  have := h.isProbabilityMeasure
  have := h.isProbabilityMeasure_type
  have hg : Measurable fun x s => g s x := measurable_pi_iff.2 h.measurable_field
  have hgm : Measurable fun (x : ι → X) (i : ι) (s : S) => g s (x i) :=
    measurable_pi_iff.2 fun i => hg.comp (measurable_pi_apply i)
  have hθm : Measurable fun (x : ι → X) (i : ι) => θ (x i) :=
    measurable_pi_iff.2 fun i => h.measurable_type.comp (measurable_pi_apply i)
  have hind : IndepFun (fun (x : ι → X) i => θ (x i)) (fun (x : ι → X) i s => g s (x i))
      (Measure.pi fun _ : ι => κ) :=
    iIndepFun.indepFun_pi_of_indepFun (X := fun i (x : ι → X) => θ (x i))
      (Y := fun i (x : ι → X) s => g s (x i))
      (fun i => (h.measurable_type.comp (measurable_pi_apply i)).aemeasurable)
      (fun i => (hg.comp (measurable_pi_apply i)).aemeasurable)
      (iIndepFun_pi (μ := fun _ : ι => κ) (X := fun _ x => (θ x, fun s => g s x))
        fun _ => (h.measurable_type.prodMk hg).aemeasurable)
      fun i => h.indepFun.comp_hasLaw (measurePreserving_eval (fun _ : ι => κ) i).hasLaw
        h.measurable_type.aemeasurable hg.aemeasurable
  have hmap : (Measure.pi fun _ : ι => κ).map (fun x i => θ (x i)) = Measure.pi fun _ => ν := by
    rw [Measure.pi_map_pi fun _ => h.measurable_type.aemeasurable, h.map_type]
  refine (hind.integral_comp_prod hθm.aemeasurable hgm.aemeasurable (H := uncurry H)
    (.of_bound hH.aestronglyMeasurable C (.of_forall fun p => hC p.1 p.2))).trans ?_
  rw [hmap]
  exact integral_congr_ae (.of_forall fun t => integral_map hgm.aemeasurable
    (hH.comp_measurable measurable_prodMk_left).aestronglyMeasurable)

/-- The mean over independent patterns and over an independent variable `y` of a bounded function of
`y`, of the types and of the fields: the types may be replaced by variables that are independent of
the fields. -/
theorem integral_integral_pi_eq_integral_prod (h : IsTypedGaussianField κ ν θ g q) {Y E : Type*}
    [MeasurableSpace Y] {ρ : Measure Y} [IsProbabilityMeasure ρ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Y → (ι → Θ) → (ι → S → ℝ) → E}
    (hH : StronglyMeasurable fun p : Y × (ι → Θ) × (ι → S → ℝ) => H p.1 p.2.1 p.2.2) {C : ℝ}
    (hC : ∀ y t v, ‖H y t v‖ ≤ C) :
    ∫ y, ∫ x, H y (fun i => θ (x i)) (fun i s => g s (x i)) ∂(Measure.pi fun _ : ι => κ) ∂ρ =
      ∫ p : (ι → Θ) × Y, ∫ x, H p.2 p.1 (fun i s => g s (x i)) ∂(Measure.pi fun _ : ι => κ)
        ∂((Measure.pi fun _ : ι => ν).prod ρ) := by
  have := h.isProbabilityMeasure
  have := h.isProbabilityMeasure_type
  have hgm := h.measurable_field
  have hHx : StronglyMeasurable fun p : ((ι → Θ) × Y) × (ι → X) =>
      H p.1.2 p.1.1 fun i s => g s (p.2 i) :=
    hH.comp_measurable (by fun_prop : Measurable fun p : ((ι → Θ) × Y) × (ι → X) =>
      (p.1.2, (p.1.1, fun i s => g s (p.2 i))))
  refine Eq.trans ?_ (integral_prod_symm _ (.of_bound (hHx.integral_prod_right'
    (ν := Measure.pi fun _ : ι => κ)).aestronglyMeasurable C (.of_forall fun p =>
      (norm_integral_le_of_norm_le_const (.of_forall fun x => hC _ _ _)).trans_eq (by simp)))).symm
  exact integral_congr_ae (.of_forall fun y => h.integral_pi_eq_integral_integral (H := H y)
    (hH.comp_measurable measurable_prodMk_left) (hC y))

end IsTypedGaussianField

/-- **A type and an independent Gaussian process.** On the product space, the first coordinate is
the type and the fields depend on the second coordinate. -/
theorem isTypedGaussianField_prod {Y : Type*} [MeasurableSpace Y] {ν : Measure Θ}
    [IsProbabilityMeasure ν] {ρ : Measure Y} {g : S → Y → ℝ} {q : S → S → ℝ}
    (hgm : ∀ s, Measurable (g s)) (hg : IsGaussianProcess g ρ) (hg0 : ∀ s, ∫ y, g s y ∂ρ = 0)
    (hgq : ∀ s s', ∫ y, g s y * g s' y ∂ρ = q s s') :
    IsTypedGaussianField (ν.prod ρ) ν Prod.fst (fun s x => g s x.2) q := by
  have := hg.isProbabilityMeasure
  have h2 := measurePreserving_snd (μ := ν) (ν := ρ)
  exact {
    measurable_type := measurable_fst
    map_type := measurePreserving_fst.map_eq
    measurable_field := fun s => (hgm s).comp measurable_snd
    isGaussianProcess := hg.comp_measurePreserving h2
    integral_eq_zero := fun s => (integral_fun_snd (g s)).trans (by simp [hg0])
    integral_mul_eq := fun s s' => (integral_fun_snd fun y => g s y * g s' y).trans (by simp [hgq])
    indepFun := indepFun_prod measurable_id (measurable_pi_iff.2 hgm) }

/-- **One type.** A Gaussian process, together with a constant type. -/
theorem isTypedGaussianField_const {κ : Measure X} {g : S → X → ℝ} {q : S → S → ℝ}
    (hgm : ∀ s, Measurable (g s)) (hg : IsGaussianProcess g κ) (hg0 : ∀ s, ∫ x, g s x ∂κ = 0)
    (hgq : ∀ s s', ∫ x, g s x * g s' x ∂κ = q s s') (t : Θ) :
    IsTypedGaussianField κ (Measure.dirac t) (fun _ => t) g q := by
  have := hg.isProbabilityMeasure
  exact {
    measurable_type := measurable_const
    map_type := by simp
    measurable_field := hgm
    isGaussianProcess := hg
    integral_eq_zero := hg0
    integral_mul_eq := hgq
    indepFun := indepFun_const_left t _ }

end ProbabilityTheory
