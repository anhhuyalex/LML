/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainMean
public import Mathlib.LinearAlgebra.Matrix.PosDef
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.HadamardLoewner
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.OptionSchurComplement
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MatrixPosSemidef
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedMeasurable
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainMartingale
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainSymmetry
import TauCeti.MeasureTheory.Integral.PosSemidef

/-!
# Mean overlaps at the levels of a tilted chain

For a bounded observable `f` of the configurations of a system in a random field, the mean overlap
at the level `j` is the mean square of the conditional mean of `f` given the first `j` steps of the
tilted chain. For two replicas whose paths separate at the level `j` it is the mean of the product
of the two values of `f`. The laws of the steps and the space of the fields are general.

## Main definitions

* `ProbabilityTheory.levelOverlap`: the mean overlap at a level.

## Main results

* `ProbabilityTheory.levelOverlap_mem_Icc`: it lies in `[0, C ^ 2]` if `|f| ≤ C`.
* `ProbabilityTheory.levelOverlap_comp_symmetry`: it is invariant under symmetries of the system.
* `ProbabilityTheory.posSemidef_levelOverlap_mul_sub`: the connected overlaps form a positive
  semidefinite matrix.
-/

@[expose] public section

open MeasureTheory Function
open scoped Matrix

namespace ProbabilityTheory

variable {n : ℕ} {T : Fin n → Type*} [∀ i, MeasurableSpace (T i)] {E : Type*} [AddCommMonoid E]

/-- **The mean overlap at a level** of the observable `f`. Let `ρ` be a measure on the
configurations and `v ω x` the energy of `ω` in the field `x`. The Gibbs mean of `f` is
`∫ f dρ.tilted (v · x)`. Its conditional mean given the first `j` steps of the tilted chain with the
steps `A i`, the laws `ν i`, the weights `ζ i` and the functions `V i` is a random variable, and
`levelOverlap` is the mean of its square. In the Parisi formula this is the mean of `f σ * f τ` for
two replicas `σ` and `τ` whose paths separate at the level `j`. -/
noncomputable def levelOverlap {Ω : Type*} [MeasurableSpace Ω] (A : ∀ i, T i → E)
    (ν : ∀ i, Measure (T i)) (ζ : ℕ → ℝ) (V : ℕ → E → ℝ) (ρ : Measure Ω) (v : Ω → E → ℝ) (j : ℕ)
    (f : Ω → ℝ) : ℝ :=
  ∫ y, tiltedChainMean A ν ζ V (fun x => ∫ ω, f ω ∂ρ.tilted fun ω => v ω x) j
    (tiltedChainPosition A j y) ^ 2 ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n)

variable {Ω : Type*} [MeasurableSpace Ω] {A : ∀ i, T i → E} {ν : ∀ i, Measure (T i)} {ζ : ℕ → ℝ}
  {V : ℕ → E → ℝ} {ρ : Measure Ω} {v : Ω → E → ℝ}

theorem levelOverlap_def (j : ℕ) (f : Ω → ℝ) : levelOverlap A ν ζ V ρ v j f =
    ∫ y, tiltedChainMean A ν ζ V (fun x => ∫ ω, f ω ∂ρ.tilted fun ω => v ω x) j
      (tiltedChainPosition A j y) ^ 2 ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n) := rfl

variable [∀ i, IsProbabilityMeasure (ν i)]
  (hV : ∀ (i : Fin n) x, V i x = logMeanExp (fun z => V (i + 1) (x + A i z)) (ν i) (ζ i))

include hV in
/-- **The overlaps are invariant under symmetries.** Let `g` be a measurable embedding of the
configurations that preserves `ρ`, and let `R` be a map of the fields with `v (g ω) x = v ω (R x)`.
If `R` fixes `0`, maps the steps of the chain to steps with the same law and preserves the last
function, then the observables `f ∘ g` and `f` have the same mean overlap at every level. -/
theorem levelOverlap_comp_symmetry {g : Ω → Ω} (hg : MeasurePreserving g ρ ρ)
    (hgi : MeasurableEmbedding g) {R : E → E} {Θ : ∀ i, T i ≃ᵐ T i}
    (hΘ : ∀ i, MeasurePreserving (Θ i) (ν i) (ν i))
    (hR : ∀ i x z, R (x + A i z) = R x + A i (Θ i z)) (hR0 : R 0 = 0)
    (hVn : ∀ x, V n (R x) = V n x) (hv : ∀ ω x, v (g ω) x = v ω (R x)) {j : ℕ} (hj : j ≤ n)
    (f : Ω → ℝ) :
    levelOverlap A ν ζ V ρ v j (fun ω => f (g ω)) = levelOverlap A ν ζ V ρ v j f := by
  have h1 (x : E) : ∫ ω, f (g ω) ∂ρ.tilted (fun ω => v ω (R x)) =
      ∫ ω, f ω ∂ρ.tilted fun ω => v ω x := by
    simp only [← hv, integral_tilted]
    rw [hg.integral_comp hgi fun ω => Real.exp (v ω x),
      ← hg.integral_comp hgi fun ω => (Real.exp (v ω x) / ∫ ω, Real.exp (v ω x) ∂ρ) • f ω]
  have hP := measurePreserving_tilted_tiltedChainLogDensity hΘ hR hV hVn hR0
  rw [levelOverlap_def, ← hP.integral_comp (MeasurableEquiv.piCongrRight Θ).measurableEmbedding]
  simp only [tiltedChainPosition_comp_symmetry hR0 hR hj,
    tiltedChainMean_comp_symmetry hΘ hR hV hVn _ hj, h1]
  rfl

variable [MeasurableSpace E] [MeasurableAdd₂ E] [IsProbabilityMeasure ρ]
  (hA : ∀ i, Measurable (A i)) (hVm : ∀ j ≤ n, Measurable (V j))
  (hi : ∀ (i : Fin n) x, Integrable (fun z => Real.exp (ζ i * V (i + 1) (x + A i z))) (ν i))
  (hvm : Measurable (uncurry v)) (hvi : ∀ x, Integrable (fun ω => Real.exp (v ω x)) ρ)

local notation "𝐏" => Measure.tilted (Measure.pi ν) (tiltedChainLogDensity A ζ V n)

local notation "⟪" f "⟫[" j "]" => fun x => tiltedChainMean A ν ζ V
  (fun x => ∫ ω, f ω ∂Measure.tilted ρ fun ω => v ω x) j x

include hA hVm hi hvm hvi

/-- The conditional means of a bounded observable are measurable and satisfy the same bound. -/
private theorem levelMean_facts {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C)
    {j : ℕ} (hj : j ≤ n) : Measurable ⟪f⟫[j] ∧ ∀ x, |⟪f⟫[j] x| ≤ C :=
  ⟨measurable_tiltedChainMean hA hVm (stronglyMeasurable_integral_tilted_dep
    (e := fun x ω => v ω x) (hvm.comp measurable_swap) (Y := fun _ ω => f ω)
      (hf.comp measurable_snd).stronglyMeasurable).measurable hj,
    abs_tiltedChainMean_le hi (fun x => norm_integral_tilted_le_of_ae_norm_le
      (Y := f) (hvi x) (ae_of_all _ hC)) hj⟩

omit [IsProbabilityMeasure ρ] [MeasurableAdd₂ E] [MeasurableSpace E] in
omit hA hVm hvm in
/-- The conditional means of the constant `1` are `1`. -/
private theorem levelMean_one [NeZero ρ] {j : ℕ} (hj : j ≤ n) (x : E) :
    ⟪(fun _ => (1 : ℝ))⟫[j] x = 1 := by
  have h (x : E) : ∫ _ω, (1 : ℝ) ∂ρ.tilted (fun ω => v ω x) = 1 := by
    have := isProbabilityMeasure_tilted (hvi x)
    simp
  simp only [h]
  refine (congrFun (eq_tiltedChainMean (g := fun _ _ => (1 : ℝ)) rfl (fun i x => ?_) hj) x).symm
  have := isProbabilityMeasure_tilted (hi i x)
  simp

omit hvm in
include hV in
/-- The mean overlap of the constant `1` is `1`. -/
theorem levelOverlap_one {j : ℕ} (hj : j ≤ n) :
    levelOverlap A ν ζ V ρ v j (fun _ => 1) = 1 := by
  have := isProbabilityMeasure_tilted_tiltedChainLogDensity hA hVm hi hV le_rfl
  simp only [levelOverlap_def]
  rw [integral_congr_ae (ae_of_all _ fun y => congrArg (· ^ 2) (levelMean_one hi hvi hj _))]
  simp

include hV in
/-- The mean overlap of an observable with `|f| ≤ C` lies in `[0, C ^ 2]`. -/
theorem levelOverlap_mem_Icc {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C)
    {j : ℕ} (hj : j ≤ n) : levelOverlap A ν ζ V ρ v j f ∈ Set.Icc 0 (C ^ 2) := by
  have := isProbabilityMeasure_tilted_tiltedChainLogDensity hA hVm hi hV le_rfl
  obtain ⟨-, h⟩ := levelMean_facts hA hVm hi hvm hvi hf hC hj
  refine ⟨integral_nonneg fun y => sq_nonneg _, ?_⟩
  refine (integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (integrable_const (C ^ 2))
    (ae_of_all _ fun y => ?_)).trans_eq (by simp)
  exact sq_le_sq' (abs_le.1 (h _)).1 (abs_le.1 (h _)).2

variable {κ : Type*} [Finite κ] {f : κ → Ω → ℝ} (hf : ∀ u, Measurable (f u)) {C : ℝ}
  (hC : ∀ u ω, |f u ω| ≤ C)

include hf hC

/-- The means of the products of bounded observables at a level form a positive semidefinite
matrix. -/
private theorem posSemidef_levelMean_mul {j : ℕ} (hj : j ≤ n) (x : E) :
    (Matrix.of fun u u' => ⟪(fun ω => f u ω * f u' ω)⟫[j] x).PosSemidef := by
  have := Fintype.ofFinite κ
  have hC2 (u u' : κ) (ω : Ω) : |f u ω * f u' ω| ≤ C * C := by
    rw [abs_mul]
    exact mul_le_mul (hC u ω) (hC u' ω) (abs_nonneg _) ((abs_nonneg _).trans (hC u ω))
  have hm (g : Ω → ℝ) (hg : Measurable g) : Measurable fun x => ∫ ω, g ω ∂ρ.tilted fun ω => v ω x :=
    (stronglyMeasurable_integral_tilted_dep (e := fun x ω => v ω x) (hvm.comp measurable_swap)
      (Y := fun _ ω => g ω) (hg.comp measurable_snd).stronglyMeasurable).measurable
  have hb (g : Ω → ℝ) (B : ℝ) (hB : ∀ ω, |g ω| ≤ B) (x : E) :
      |∫ ω, g ω ∂ρ.tilted fun ω => v ω x| ≤ B :=
    norm_integral_tilted_le_of_ae_norm_le (Y := g) (hvi x) (ae_of_all _ hB)
  refine .of_dotProduct_mulVec_nonneg (by ext u u'; simp [mul_comm]) fun w => ?_
  have hb2 (p : κ × κ) := hb _ _ (hC2 p.1 p.2)
  have h1 := tiltedChainMean_sum hA hVm hi (Finset.univ : Finset (κ × κ))
    (fun p => w p.1 * w p.2) (f := fun p x => ∫ ω, f p.1 ω * f p.2 ω ∂ρ.tilted fun ω => v ω x)
    (fun p _ => hm _ ((hf p.1).mul (hf p.2))) (fun p _ => ⟨_, hb2 p⟩) hj x
  have h2 : star w ⬝ᵥ (Matrix.of fun u u' => ⟪(fun ω => f u ω * f u' ω)⟫[j] x).mulVec w =
      ∑ p : κ × κ, w p.1 * w p.2 * ⟪(fun ω => f p.1 ω * f p.2 ω)⟫[j] x := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => by ring
  have h3 (x : E) : ∑ p : κ × κ, w p.1 * w p.2 * ∫ ω, f p.1 ω * f p.2 ω ∂ρ.tilted (fun ω => v ω x) =
      ∫ ω, (∑ u, w u * f u ω) ^ 2 ∂ρ.tilted fun ω => v ω x := by
    have := isProbabilityMeasure_tilted (hvi x)
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun p _ => (Integrable.of_bound
      ((hf p.1).mul (hf p.2)).aestronglyMeasurable _ (ae_of_all _ (hC2 p.1 p.2))).const_mul _]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [pow_two, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => by ring
  rw [h2, ← h1]
  have h4 : tiltedChainMean A ν ζ V (fun _ => (0 : ℝ)) j x = 0 :=
    abs_nonpos_iff.1 (abs_tiltedChainMean_le hi (C := 0) (by simp) hj x)
  refine h4.symm.trans_le (tiltedChainMean_mono hA hVm hi measurable_const
    (Finset.measurable_fun_sum _ fun p _ => (hm _ ((hf p.1).mul (hf p.2))).const_mul _) (C := 0)
    (D := ∑ p : κ × κ, |w p.1 * w p.2| * (C * C)) (by simp) (fun x => ?_) (fun x => ?_) hj x)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb2 p x) (abs_nonneg _)
  · rw [h3]
    exact integral_nonneg fun ω => sq_nonneg _

include hV in
/-- **The connected overlaps form a positive semidefinite matrix:** for bounded observables `f u`
the matrix of the numbers `q (f u * f v) - q (f u) * q (f v)`, where `q` is the mean overlap at a
level `j`, is positive semidefinite. -/
theorem posSemidef_levelOverlap_mul_sub {j : ℕ} (hj : j ≤ n) :
    (Matrix.of fun u u' => levelOverlap A ν ζ V ρ v j (fun ω => f u ω * f u' ω) -
      levelOverlap A ν ζ V ρ v j (f u) * levelOverlap A ν ζ V ρ v j (f u')).PosSemidef := by
  have hP := isProbabilityMeasure_tilted_tiltedChainLogDensity hA hVm hi hV le_rfl
  have hC2 (u u' : κ) (ω : Ω) : |f u ω * f u' ω| ≤ C * C := by
    rw [abs_mul]
    exact mul_le_mul (hC u ω) (hC u' ω) (abs_nonneg _) ((abs_nonneg _).trans (hC u ω))
  have hf2 (u u' : κ) : Measurable fun ω => f u ω * f u' ω := (hf u).mul (hf u')
  have hpos := measurable_tiltedChainPosition hA j
  have hm1 (u : κ) := levelMean_facts hA hVm hi hvm hvi (hf u) (hC u) hj
  have hm2 (u u' : κ) := levelMean_facts hA hVm hi hvm hvi (hf2 u u') (hC2 u u') hj
  have h1 (x : E) : (Matrix.of fun u u' => ⟪(fun ω => f u ω * f u' ω)⟫[j] x ^ 2 -
      ⟪(f u)⟫[j] x ^ 2 * ⟪(f u')⟫[j] x ^ 2).PosSemidef := by
    have h2 := posSemidef_levelMean_mul hA hVm hi hvm hvi
      (f := fun (u : Option κ) ω => u.elim 1 fun u => f u ω) (C := max 1 C)
      (Option.rec measurable_const hf) (Option.rec (by simp) fun u ω => (hC u ω).trans
        (le_max_right _ _)) hj x
    have h3 := h2.sub_mul_of_option (by simpa using levelMean_one hi hvi hj x)
    simp only [Matrix.of_apply, Option.elim, mul_one, one_mul] at h3
    exact Matrix.PosSemidef.sq_sub_sq_mul_star_sq h3
  have hi1 {g : E → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
      Integrable (fun y => g (tiltedChainPosition A j y)) 𝐏 :=
    .of_bound (hg.comp hpos).aestronglyMeasurable B (ae_of_all _ fun y => hB _)
  have hsq {t B : ℝ} (h : |t| ≤ B) : |t ^ 2| ≤ B ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have i1 (u u' : κ) := hi1 ((hm2 u u').1.pow_const 2) fun x => hsq ((hm2 u u').2 x)
  have i2 (u u' : κ) : Integrable (fun y => ⟪(f u)⟫[j] (tiltedChainPosition A j y) ^ 2 *
      ⟪(f u')⟫[j] (tiltedChainPosition A j y) ^ 2) 𝐏 :=
    hi1 (((hm1 u).1.pow_const 2).mul ((hm1 u').1.pow_const 2)) (B := C ^ 2 * C ^ 2) fun x => by
      refine (abs_mul _ _).trans_le ?_
      exact mul_le_mul (hsq ((hm1 u).2 x)) (hsq ((hm1 u').2 x)) (abs_nonneg _) (sq_nonneg C)
  have h3 := TauCeti.posSemidef_integral (ae_of_all 𝐏 fun y => h1 (tiltedChainPosition A j y))
    fun u u' => (i1 u u').sub (i2 u u')
  have h4 := Matrix.posSemidef_covariance_of_bounded 𝐏
    (fun u y => ⟪(f u)⟫[j] (tiltedChainPosition A j y) ^ 2)
    (fun u => ((hm1 u).1.comp hpos).pow_const 2) (B := C ^ 2) fun u y => hsq ((hm1 u).2 _)
  convert h3.add h4 using 1
  ext u u'
  simp only [Matrix.add_apply, Matrix.of_apply, levelOverlap]
  rw [integral_sub (i1 u u') (i2 u u')]
  ring

end ProbabilityTheory
