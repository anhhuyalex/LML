/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Gaussian.GaussianFreeEnergyComparison
public import LeanMachineLearning.SpinGlasses.Gibbs.GibbsMeasure
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianVector
public import LeanMachineLearning.ForMathlib.Probability.Moments.Variance

/-!
# Splitting the free energy of a Gaussian field into a common part and a small part

In a cavity argument the energy of the large system is the sum of the energy `X'` of a smaller
system `S` and of an independent field `V` that also depends on new coordinates `E`. The free energy
is then the free energy of `X'` plus the mean of `log ∫ ∑ e, exp (V (s, e)) dG(s)`, where `G` is the
Gibbs measure of `X'`. If the energies are Gaussian, then it is enough that the covariances have
this form up to a small error.

## Main declarations

* `SpinGlasses.integral_log_sum_exp_add_prod_eq`: the exact identity, for any random energies.
* `SpinGlasses.abs_integral_log_sum_exp_sub_gibbs_le_of_covariance`: the approximate identity for
  Gaussian fields.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

/-- **Adding an independent field to a random energy, with new coordinates.**  Let `X'` be a random
energy on a finite set `S`, and let `V` be a field on `S × E`, independent of `X'`. The mean free
energy of `X' s + V (s, e)` on `S × E` is the mean free energy of `X'` plus
`𝔼 log ∫ ∑ e, exp (V (s, e)) dG(s)`, where `G` is the Gibbs measure of `X'`. -/
theorem integral_log_sum_exp_add_prod_eq {S E Ω Ω' : Type*} [Fintype S] [Nonempty S] [Fintype E]
    [Nonempty E] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {X' : S → Ω' → ℝ} {V : S × E → Ω → ℝ}
    (hX' : ∀ s, Integrable (X' s) P') (hV : ∀ x, Integrable (V x) P) :
    Integrable (fun ω' => ∫ ω, Real.log (∫ s, ∑ e, Real.exp (V (s, e) ω)
      ∂(Measure.count.tilted fun s => X' s ω')) ∂P) P' ∧
    ∫ p, Real.log (∑ x, Real.exp (X' x.1 p.1 + V x p.2)) ∂(P'.prod P) =
      ∫ ω', Real.log (∑ s, Real.exp (X' s ω')) ∂P' +
        ∫ ω', ∫ ω, Real.log (∫ s, ∑ e, Real.exp (V (s, e) ω)
          ∂(Measure.count.tilted fun s => X' s ω')) ∂P ∂P' := by
  have e : ∀ p : Ω' × Ω, Real.log (∑ x : S × E, Real.exp (X' x.1 p.1 + V x p.2)) =
      Real.log (∑ s, Real.exp (X' s p.1)) + Real.log (∫ s, ∑ e, Real.exp (V (s, e) p.2)
        ∂(Measure.count.tilted fun s => X' s p.1)) := fun p => by
    rw [log_integral_count_tilted _ _ fun s => Finset.sum_pos (fun e _ => Real.exp_pos _)
      Finset.univ_nonempty, add_sub_cancel, Fintype.sum_prod_type]
    simp only [Real.exp_add, Finset.mul_sum]
  have h0 : ∀ x : S × E, Integrable (fun p : Ω' × Ω => X' x.1 p.1 + V x p.2) (P'.prod P) :=
    fun x => ((hX' x.1).comp_fst P).add ((hV x).comp_snd P')
  have h1 := integrable_log_sum_exp (H := fun (p : Ω' × Ω) (x : S × E) => X' x.1 p.1 + V x p.2) h0
  have h2 : Integrable (fun p : Ω' × Ω => Real.log (∑ s, Real.exp (X' s p.1))) (P'.prod P) :=
    (integrable_log_sum_exp (H := fun ω s => X' s ω) hX').comp_fst P
  have h3 := (h1.sub h2).congr (ae_of_all _ fun p => sub_eq_of_eq_add' (e p))
  refine ⟨h3.integral_prod_left, ?_⟩
  rw [integral_congr_ae (ae_of_all _ e), integral_add h2 h3, integral_prod _ h3,
    integral_fun_fst fun ω' => Real.log (∑ s, Real.exp (X' s ω')), probReal_univ, one_smul]

/-- **The free energy of a Gaussian field that is almost a sum of a common part and a small part.**
Let `X` be a centered Gaussian field on a finite set `C ≃ S × E`. Let `X'` and `V` be centered
Gaussian fields on `S` and on `S × E`. If the covariance of `X` differs by at most `δ` from the sum
of the covariances of `X'` and `V`, then the mean free energy of `X` differs by at most `δ` from
the mean free energy of `X'` plus `𝔼 log ∫ ∑ e, exp (V (s, e)) dG(s)`, where `G` is the Gibbs
measure of `X'`. -/
theorem abs_integral_log_sum_exp_sub_gibbs_le_of_covariance {S E C Ω₁ Ω Ω' : Type*} [Fintype S]
    [Nonempty S] [Fintype E] [Nonempty E] [Fintype C] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω₁] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P₁ : Measure Ω₁} {P : Measure Ω} {P' : Measure Ω'} (φ : S × E ≃ C) {X : C → Ω₁ → ℝ}
    {X' : S → Ω' → ℝ} {V : S × E → Ω → ℝ} {δ : ℝ} (hX : HasGaussianLaw (fun ω c => X c ω) P₁)
    (hX' : HasGaussianLaw (fun ω s => X' s ω) P') (hV : HasGaussianLaw (fun ω x => V x ω) P)
    (hX0 : ∀ c, ∫ ω, X c ω ∂P₁ = 0) (hX'0 : ∀ s, ∫ ω, X' s ω ∂P' = 0)
    (hV0 : ∀ x, ∫ ω, V x ω ∂P = 0)
    (hδ : ∀ x y, |∫ ω, X (φ x) ω * X (φ y) ω ∂P₁ -
      (∫ ω, X' x.1 ω * X' y.1 ω ∂P' + ∫ ω, V x ω * V y ω ∂P)| ≤ δ) :
    |∫ ω, Real.log (∑ c, Real.exp (X c ω)) ∂P₁ - ∫ ω', Real.log (∑ s, Real.exp (X' s ω')) ∂P' -
      ∫ ω', ∫ ω, Real.log (∫ s, ∑ e, Real.exp (V (s, e) ω)
        ∂(Measure.count.tilted fun s => X' s ω')) ∂P ∂P'| ≤ δ := by
  have := hX'.isProbabilityMeasure
  have := hV.isProbabilityMeasure
  let L : (S → ℝ) × (S × E → ℝ) →L[ℝ] (S × E → ℝ) := ContinuousLinearMap.pi fun x =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) x.1).comp (.fst ℝ _ _) +
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S × E => ℝ) x).comp (.snd ℝ _ _)
  have hY : HasGaussianLaw (fun (p : Ω' × Ω) (x : S × E) => X' x.1 p.1 + V x p.2) (P'.prod P) :=
    (hX'.prodMk_prod hV).map L
  have hXφ : HasGaussianLaw (fun ω x => X (φ x) ω) P₁ :=
    hX.map (ContinuousLinearMap.pi fun x => .proj (R := ℝ) (φ := fun _ : C => ℝ) (φ x))
  have hL' : ∀ s, MemLp (X' s) 2 P' := fun s => (hX'.eval s).memLp_two
  have hLV : ∀ x, MemLp (V x) 2 P := fun x => (hV.eval x).memLp_two
  have key := abs_integral_log_sum_exp_sub_le_of_covariance
    (X := fun (x : S × E) (p : Ω' × Ω) => X' x.1 p.1 + V x p.2)
    (Y := fun x => X (φ x)) hY hXφ (fun x => by
      rw [integral_add (((hL' _).integrable one_le_two).comp_fst P)
        (((hLV x).integrable one_le_two).comp_snd P'), integral_fun_fst, integral_fun_snd, hX'0,
        hV0, smul_zero, smul_zero, add_zero]) (fun x => hX0 _) (fun x y => by
      rw [integral_add_mul_add_prod (hL' _) (hL' _) (hLV x) (hLV y) (hV0 x) (hV0 y)]
      exact hδ x y) 0
  simp only [Pi.zero_apply, add_zero] at key
  rw [(integral_log_sum_exp_add_prod_eq (fun s => (hL' s).integrable one_le_two)
    fun x => (hLV x).integrable one_le_two).2,
    integral_congr_ae (ae_of_all _ fun ω => congrArg Real.log
      (φ.sum_comp fun c => Real.exp (X c ω)))] at key
  rwa [← sub_sub] at key

end SpinGlasses
