/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.IntegrableStepPath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherTrainingLoss
public import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Sharpness of the Parisi formula with a teacher

The limit of the free energy of the Ising perceptron with a teacher is the largest of three numbers:
the supremum of the variational values over the overlaps `s ∈ (-1, 1)`, and the values of the two
configurations `τ` and `-τ`. The formula is an equality. This file shows that its form cannot be
simplified, and that the error bound for the minimal training loss is optimal.

* **The value of the teacher is needed.** The variational value at an overlap in `(-1, 1)` does not
  change if the activation function `f θ z` is changed on a null set. For the bounded activation
  `f θ z y = c` if `y = z`, and `0` otherwise, the supremum over `(-1, 1)` is `0`, but the limit of
  the free energy is `max 0 (α c - log 2)`.
* **The error bound `β⁻¹ log 2` for the minimal training loss is optimal.** For the loss `0` if
  `y = z`, and `1` otherwise, only the teacher has a small loss. The error is equal to `β⁻¹ log 2`
  for all `β ≥ α⁻¹ log 2`.

## Main results

* `SpinGlasses.teacherParisiValue_congr_of_ae_eq`: the variational values depend only on the
  activation functions up to null sets.
* `SpinGlasses.tendsto_integral_isingPatternFreeEnergy_teacher_indicator`: the value of the teacher
  is needed.
* `SpinGlasses.inv_mul_sub_iInf_eq_of_teacher_indicator_loss`: the optimal error.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 2.3, is the formula
  without a teacher. The statements of this file are not in that paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f g : Θ → ℝ → ℝ → ℝ} {C : ℝ≥0} {α s : ℝ}

/-- **The value of the recursion at a monotone path depends only on the terminal function up to null
sets,** for bounded measurable functions and the total variance `1`. -/
theorem monotonePathRecursion_congr_of_ae_eq {f g : ℝ → ℝ} {B : ℝ} (hf : Measurable f)
    (hg : Measurable g) (hfB : ∀ x, |f x| ≤ B) (hgB : ∀ x, |g x| ≤ B)
    (h : f =ᵐ[gaussianReal 0 1] g) {q : ℝ → ℝ} (hq : IsMonotonePath 1 q) :
    monotonePathRecursion f 1 q = monotonePathRecursion g 1 q := by
  refine (sub_eq_zero.1 (abs_nonpos_iff.1 ?_)).symm
  refine abs_monotonePathRecursion_sub_le_of_forall_stepPath hf
    (isBigO_one_add_abs_of_forall_abs_le hfB) hg (isBigO_one_add_abs_of_forall_abs_le hgB)
    (fun k ζ p hp hT => (abs_stepPathRecursion_sub_le_of_abs_le hf hg hfB hgB hp hT).trans_eq ?_) hq
  rw [integral_eq_zero_of_ae (h.mono fun y hy => by simp [hy]), mul_zero]

omit [IsProbabilityMeasure ν] in
/-- **The variational value at an overlap `s ∈ (-1, 1)` depends only on the activation functions up
to null sets:** two bounded measurable activations have the same value if `f θ z = g θ z` almost
everywhere, for almost all `(θ, z)`. At the overlaps `1` and `-1` this is false, because there the
field of the configuration is a function of the field `z` of the teacher. -/
theorem teacherParisiValue_congr_of_ae_eq
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hg : Measurable fun x : Θ × ℝ × ℝ => g x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (hC' : ∀ θ z y, |g θ z y| ≤ C)
    (h : ∀ᵐ θ ∂ν.prod (gaussianReal 0 1), f θ.1 θ.2 =ᵐ[volume] g θ.1 θ.2)
    (α : ℝ) (hs : s ∈ Ioo (-1) 1) : teacherParisiValue ν f α s = teacherParisiValue ν g α s := by
  have hs2 : 0 < 1 - s ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one s).2 (abs_lt.2 hs))
  have hq (z : ℝ) : QuasiMeasurePreserving (fun y : ℝ => s * z + √(1 - s ^ 2) * y)
      (gaussianReal 0 1) volume := by
    refine ⟨by fun_prop, ?_⟩
    have e : (gaussianReal 0 1).map (fun y : ℝ => s * z + √(1 - s ^ 2) * y) =
        gaussianReal (s * z) (.mk (√(1 - s ^ 2) ^ 2) (sq_nonneg _)) := by
      simp
    rw [e]
    refine gaussianReal_absolutelyContinuous _ fun h0 => ?_
    exact (pow_pos (Real.sqrt_pos.2 hs2) 2).ne' (congrArg NNReal.toReal h0)
  have hi (q : ℝ → ℝ) (hqm : IsMonotonePath 1 q) :
      ∫ θ, monotonePathRecursion (fun y => f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y)) 1
        (fun u => max ((q u - s ^ 2) / (1 - s ^ 2)) 0) ∂ν.prod (gaussianReal 0 1) =
      ∫ θ, monotonePathRecursion (fun y => g θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y)) 1
        (fun u => max ((q u - s ^ 2) / (1 - s ^ 2)) 0) ∂ν.prod (gaussianReal 0 1) :=
    integral_congr_ae (h.mono fun θ hθ => monotonePathRecursion_congr_of_ae_eq (B := C)
      ((measurable_uncurry_overlap hf s).of_uncurry_left (x := θ))
      ((measurable_uncurry_overlap hg s).of_uncurry_left (x := θ)) (fun _ => hC _ _ _)
      (fun _ => hC' _ _ _) ((hq θ.2).ae_eq_comp hθ) (hqm.max_sub_div (sub_pos.1 hs2)))
  rw [teacherParisiValue_def, teacherParisiValue_def]
  exact congrArg EReal.toReal (iInf_congr fun q => iInf_congr fun hqm => by rw [hi q hqm])

/-- The supremum of the variational values for a constant activation `c` is `α c`: the free energy
per spin is `(M / N) c` for all `N ≥ 1`. -/
theorem iSup_teacherParisiValue_const (hα : 0 < α) (c : ℝ) :
    ⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν (fun _ _ _ => c) α s = α * c := by
  have hM := (tendsto_nat_floor_mul_div_atTop hα.le).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := tendsto_integral_isingPatternFreeEnergy_teacher_of_continuousAt (ν := ν)
    (f := fun _ _ _ => c) (C := ‖c‖₊) measurable_const (fun _ _ _ => le_rfl) hα
    hM (fun _ _ => 1)
    (ae_of_all _ fun _ => ⟨continuousAt_const, continuousAt_const⟩)
  refine tendsto_nhds_unique h ((hM.mul_const c).congr
    fun N => ?_)
  simp [isingPatternFreeEnergy_def, div_eq_inv_mul, mul_assoc]

/-- The supremum of the variational values is `α c` if `f θ z` is equal to `c` almost everywhere,
for almost all `(θ, z)`. -/
theorem iSup_teacherParisiValue_eq_mul_of_ae_eq
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (hα : 0 < α) {c : ℝ} (hc : |c| ≤ C)
    (h : ∀ᵐ θ ∂ν.prod (gaussianReal 0 1), ∀ᵐ y, f θ.1 θ.2 y = c) :
    ⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s = α * c := by
  rw [← iSup_teacherParisiValue_const (ν := ν) hα c]
  exact iSup_congr fun s => teacherParisiValue_congr_of_ae_eq hf measurable_const hC
    (fun _ _ _ => hc) h α s.property

/-- **The value of the teacher is needed in the Parisi formula.** Let `f θ z y = c` if `y = z`, and
`f θ z y = 0` otherwise, and let `M N / N → α > 0`. The supremum of the variational values over the
overlaps in `(-1, 1)` is `0`, but the mean free energy per spin tends to `max 0 (α c - log 2)`. This
is larger if `α c > log 2`. So the continuity in
`tendsto_integral_isingPatternFreeEnergy_teacher_of_continuousAt` cannot be dropped. -/
theorem tendsto_integral_isingPatternFreeEnergy_teacher_indicator (hα : 0 < α) (c : ℝ≥0)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (τ : ∀ N, Fin N → ℤˣ) :
    (⨆ s : Ioo (-1 : ℝ) 1,
      teacherParisiValue ν (fun _ z y => if y = z then (c : ℝ) else 0) α s) = 0 ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy
      teacherEnergy[N, fun _ z y => if y = z then (c : ℝ) else 0, τ N] x
        ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
          (𝓝 (max 0 (α * c - Real.log 2))) := by
  have hf : Measurable fun x : Θ × ℝ × ℝ => if x.2.2 = x.2.1 then (c : ℝ) else 0 :=
    .ite (measurableSet_eq_fun (by fun_prop) (by fun_prop)) measurable_const measurable_const
  have hC (θ : Θ) (z y : ℝ) : |if y = z then (c : ℝ) else 0| ≤ c := by
    split_ifs <;> simp
  have h1 := iSup_teacherParisiValue_eq_mul_of_ae_eq (ν := ν) hf hC hα (c := 0) (by simp)
    (ae_of_all _ fun θ => (Measure.ae_ne volume θ.2).mono fun y hy => ite_eq_right hy)
  rw [mul_zero] at h1
  refine ⟨h1, ?_⟩
  have h2 : ∫ θ : Θ × ℝ, (if -θ.2 = θ.2 then (c : ℝ) else 0) ∂ν.prod (gaussianReal 0 1) = 0 :=
    integral_eq_zero_of_ae ((Measure.quasiMeasurePreserving_snd.ae
      ((gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le (Measure.ae_ne volume 0))).mono
        fun θ hθ =>
        ite_eq_right fun h => hθ (by linarith))
  have h := tendsto_integral_isingPatternFreeEnergy_teacher (ν := ν) hf hC hα hM τ
  simp only [h1, h2, ite_true, integral_const, probReal_univ, one_smul, mul_zero, zero_sub] at h
  rwa [max_eq_left (b := -Real.log 2) (by linarith [mul_nonneg hα.le c.coe_nonneg])] at h

/-- **The error bound for the minimal training loss is optimal.** Let the loss be `0` if `y = z`,
and `1` otherwise, and let `P β` be the limit of the free energy per spin for `-β` times the loss,
as in `tendsto_integral_abs_min_loss_teacher_sub`. There `-β⁻¹ P β` is above the limit of the
minimal training loss by at most `β⁻¹ log 2`. For this loss there is equality for all `β` with `α β
≥ log 2`. -/
theorem inv_mul_sub_iInf_eq_of_teacher_indicator_loss (hα : 0 < α) {P : ℝ → ℝ}
    (hP : ∀ β > 0, P β = max (⨆ s : Ioo (-1 : ℝ) 1,
        teacherParisiValue ν (fun _ z y => -(β * if y = z then (0 : ℝ) else 1)) α s)
      (max (α * ∫ θ : Θ × ℝ, -(β * if θ.2 = θ.2 then (0 : ℝ) else 1) ∂ν.prod (gaussianReal 0 1) -
          Real.log 2)
        (α * ∫ θ : Θ × ℝ, -(β * if -θ.2 = θ.2 then (0 : ℝ) else 1) ∂ν.prod (gaussianReal 0 1) -
          Real.log 2))) {β : ℝ} (hβ : 0 < β) (hαβ : Real.log 2 ≤ α * β) :
    -(β⁻¹ * P β) - ⨅ γ : Ioi (0 : ℝ), -((γ : ℝ)⁻¹ * P γ) = β⁻¹ * Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hval (γ : ℝ) (hγ : 0 < γ) : P γ = max (-(α * γ)) (-Real.log 2) := by
    have h1 := iSup_teacherParisiValue_eq_mul_of_ae_eq (ν := ν) (C := γ.toNNReal)
      (f := fun _ z y => -(γ * if y = z then (0 : ℝ) else 1))
      ((Measurable.ite (measurableSet_eq_fun (by fun_prop) (by fun_prop)) measurable_const
        measurable_const).const_mul γ).neg
      (fun θ z y => by split_ifs <;> simp [abs_of_pos hγ, hγ.le]) hα (c := -γ)
      (by simp [abs_of_pos hγ, hγ.le])
      (ae_of_all _ fun θ => (Measure.ae_ne volume θ.2).mono fun y hy => by simp [hy])
    have h2 : ∫ θ : Θ × ℝ, -(γ * if -θ.2 = θ.2 then (0 : ℝ) else 1) ∂ν.prod (gaussianReal 0 1) =
        -γ := by
      rw [integral_congr_ae (g := fun _ => -γ) ((Measure.quasiMeasurePreserving_snd.ae
        ((gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le (Measure.ae_ne volume 0))).mono
          fun θ hθ => by simp [neg_eq_self, hθ])]
      simp
    rw [hP γ hγ, h1, h2]
    simp only [ite_true, mul_zero, neg_zero, integral_const, smul_zero, zero_sub, mul_neg]
    rw [max_left_comm, max_eq_left (a := -(α * γ)) (by linarith), max_comm]
  have hinf : ⨅ γ : Ioi (0 : ℝ), -((γ : ℝ)⁻¹ * P γ) = 0 := by
    refine iInf_Ioi_eq_of_sub_mem_Icc (x := fun γ => -(γ⁻¹ * P γ)) (C := Real.log 2) fun γ hγ => ?_
    rw [sub_zero, hval γ hγ, ← mul_neg]
    exact ⟨mul_nonneg (inv_pos.2 hγ).le (neg_nonneg.2 (max_le (neg_nonpos.2 (mul_pos hα hγ).le)
      (neg_nonpos.2 hl.le))), mul_le_mul_of_nonneg_left (neg_le.1 (le_max_right _ _))
        (inv_pos.2 hγ).le⟩
  rw [hinf, hval β hβ, max_eq_right (neg_le_neg hαβ)]
  ring

end SpinGlasses
