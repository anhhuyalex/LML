/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.Approximation.MaureySampling
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Maurey's sampling lemma in `L₂(P)`

Let `F w` be functions in `L₂(P)` that depend on a random parameter `w` with law `ν`, and let
`f x = ∫ F w x dν(w)`. If `‖F w‖² ≤ C` in `L₂(P)` for almost all `w`, then for every `k ≥ 1` there
are parameters `w₁, …, w_k` with `‖f - (1/k) ∑ᵢ F wᵢ‖² ≤ C / k` in `L₂(P)`. This is Lemma 3.1 of
Telgarsky's notes for the Hilbert space `L₂(P)`, stated with integrals.

## Main results

* `L2_mean_of_L2`: the mean `f` lies in `L₂(P)`.
* `pointwise_maurey_bound`: the bound for the expectation at one point `x`.
* `exists_le_integral_sq_of_mean`: the existence of the parameters, outside a given null set.

## References

* M. Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27, Section 3.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace Approximation.Sampling

/-! ### Maurey in `L₂(P)`, stated with integrals

Issue 1 of the notes: "what is the appropriate Hilbert space?  We'll use `⟪f, g⟫ = ∫ f g dP`."

Formally one could take `H := MeasureTheory.Lp ℝ 2 P` and feed it to `maureySampling`.  We
deliberately do *not*: `Lp` elements are a.e.-equivalence classes, and turning a family
`F : Ω_w → Ω_x → ℝ` into a *measurable* map `Ω_w → Lp ℝ 2 P` is a substantial amount of
bookkeeping that contributes nothing mathematically.

Instead we state Maurey's lemma for `L₂(P)` directly in terms of integrals.  Fubini reduces the
whole statement to the *scalar* variance-of-the-sample-mean identity, applied separately at each
`x`, which is much cheaper: for fixed `x` the samples `F(wᵢ)(x)` are iid reals with mean `f x`.
-/

section L2Maurey

variable {Ω_w : Type*} [MeasurableSpace Ω_w] {Ω_x : Type*} [MeasurableSpace Ω_x]

/-- The coordinates of a product measure `ν^k`, composed with a measurable map `V`, are independent,
and each one has the law of `V` under `ν`. -/
lemma iid_pi (ν : Measure Ω_w) [IsProbabilityMeasure ν]
    {k : ℕ} {H : Type*} [MeasurableSpace H] (V : Ω_w → H) (hV : Measurable V) :
    iIndepFun (m := fun _ => inferInstance) (fun (i : Fin k) (ω : Fin k → Ω_w) => V (ω i))
      (Measure.pi fun _ => ν) ∧
    ∀ i : Fin k, Measure.map (fun ω : Fin k → Ω_w => V (ω i)) (Measure.pi fun _ => ν) =
      Measure.map V ν := by
  refine ⟨iIndepFun_pi fun _ => hV.aemeasurable, fun i => ?_⟩
  have h := measurePreserving_eval (fun _ : Fin k => ν) i
  exact (Measure.map_map hV h.measurable).symm.trans (congrArg _ h.map_eq)

/-- If almost all `F w` have an energy of at most `C` in `L₂(P)`, then `F` is square integrable for
the product measure. -/
private lemma memLp_uncurry_of_integral_sq_le {ν : Measure Ω_w} [IsProbabilityMeasure ν]
    {P : Measure Ω_x} [IsFiniteMeasure P] {F : Ω_w → Ω_x → ℝ}
    (hF_meas : Measurable (Function.uncurry F)) (hF_L2 : ∀ w, MemLp (F w) 2 P)
    {C : ℝ} (hC : ∀ᵐ w ∂ν, ∫ x, F w x ^ 2 ∂P ≤ C) :
    MemLp (Function.uncurry F) 2 (ν.prod P) := by
  have hsq : AEStronglyMeasurable (fun p => Function.uncurry F p ^ 2) (ν.prod P) := by fun_prop
  rw [memLp_two_iff_integrable_sq hF_meas.aestronglyMeasurable, integrable_prod_iff hsq]
  refine ⟨.of_forall fun w => (hF_L2 w).integrable_sq,
    Integrable.of_bound hsq.norm.integral_prod_right' C (hC.mono fun w hw => ?_)⟩
  simpa [abs_of_nonneg (integral_nonneg fun x => sq_nonneg (F w x))] using hw

/-- The mean `f = ∫ F w dν(w)` of functions whose energies in `L₂(P)` are at most `C` lies in
`L₂(P)`. By Jensen's inequality `f x ^ 2 ≤ ∫ F w x ^ 2 dν(w)`, and the right side is integrable by
Fubini's theorem. -/
lemma L2_mean_of_L2 {Ω_w Ω_x : Type*} [MeasurableSpace Ω_w] [MeasurableSpace Ω_x]
    (ν : Measure Ω_w) [IsProbabilityMeasure ν] (P : Measure Ω_x) [IsFiniteMeasure P]
    (F : Ω_w → Ω_x → ℝ) (f : Ω_x → ℝ)
    (hF_meas : Measurable (Function.uncurry F))
    (hF_L2 : ∀ w, MemLp (F w) 2 P)
    (hmean : ∀ x, ∫ w, F w x ∂ν = f x)
    {C : ℝ} (hC : ∀ᵐ w ∂ν, ∫ x, F w x ^ 2 ∂P ≤ C) :
    MemLp f 2 P := by
  have hF := memLp_uncurry_of_integral_sq_le hF_meas hF_L2 hC
  have hf : AEStronglyMeasurable f P :=
    (hF.integrable one_le_two).integral_prod_right.aestronglyMeasurable.congr (.of_forall hmean)
  refine (memLp_two_iff_integrable_sq hf).2
    (hF.integrable_sq.integral_prod_right.mono' (hf.pow 2) ?_)
  filter_upwards [hF.integrable_sq.prod_left_ae] with x hx
  rw [← hmean x, Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_integral_le_integral_sq hx

/-- **Maurey's lemma at one point `x`.** For independent `w₁, …, w_k` with law `ν` the average of
the numbers `F wᵢ x` has a mean squared distance of at most `∫ F w x ^ 2 dν(w) / k` from
`f x = ∫ F w x dν(w)`. This is `maureySampling` in the Hilbert space `ℝ`. -/
lemma pointwise_maurey_bound {Ω_w Ω_x : Type*} [MeasurableSpace Ω_w]
    (ν : Measure Ω_w) [IsProbabilityMeasure ν] (F : Ω_w → Ω_x → ℝ) (f : Ω_x → ℝ)
    (x : Ω_x) (hx : MemLp (fun w => F w x) 2 ν)
    (hF_sec_meas : Measurable (fun w => F w x))
    (hmean : ∫ w, F w x ∂ν = f x)
    {k : ℕ} (hk : 0 < k) :
    ∫ ω : Fin k → Ω_w, (f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2 ∂(Measure.pi fun _ : Fin k => ν) ≤
      (∫ w, F w x ^ 2 ∂ν) / k := by
  have ⟨hindep, hmap⟩ := iid_pi (k := k) ν (fun w => F w x) hF_sec_meas
  have hL2 (i : Fin k) : MemLp (fun ω : Fin k → Ω_w => F (ω i) x) 2 (Measure.pi fun _ => ν) :=
    hx.comp_measurePreserving (measurePreserving_eval _ i)
  have h := maureySampling (hL2 ⟨0, hk⟩) hk hL2 hindep fun i => (hmap i).trans (hmap _).symm
  have h1 : ∫ ω : Fin k → Ω_w, F (ω ⟨0, hk⟩) x ∂(Measure.pi fun _ => ν) = f x :=
    (integral_comp_eval (μ := fun _ : Fin k => ν) (f := fun w => F w x)
      hx.aestronglyMeasurable).trans hmean
  have h2 : ∫ ω : Fin k → Ω_w, F (ω ⟨0, hk⟩) x ^ 2 ∂(Measure.pi fun _ => ν) = ∫ w, F w x ^ 2 ∂ν :=
    integral_comp_eval (μ := fun _ : Fin k => ν) (f := fun w => F w x ^ 2)
      (hF_sec_meas.pow_const 2).aestronglyMeasurable
  simpa only [h1, h2, smul_eq_mul, Real.norm_eq_abs, sq_abs] using h

/-- **Maurey's lemma in `L₂(P)`, existence form.**
Let `ν` be a probability measure on a parameter space `Ω_w`, let `P` be a finite measure on `Ω_x`,
let `F w : Ω_x → ℝ` be an `L₂(P)` "atom" for each `w`, and suppose `f` is the mean of the atoms,
`f x = ∫ F w x dν(w)`. If almost every atom has `L₂(P)` energy at most `C`, then for each `k ≥ 1`
there are `k` parameters `w₁, …, w_k`, all avoiding a prescribed `ν`-null set `N`, with

  `‖f - k⁻¹ ∑ᵢ F(wᵢ)‖²_{L₂(P)} ≤ C / k`.

**Proof.** Let `ω = (w₁, …, w_k)` have the law `ν^k` and let `G ω x = f x - k⁻¹ ∑ᵢ F(wᵢ)(x)`, which
is square integrable for `ν^k ⊗ P`. By Fubini's theorem and `pointwise_maurey_bound`

  `𝔼_ω ∫ G ω x ^ 2 dP(x) = ∫ 𝔼_ω G ω x ^ 2 dP(x) ≤ k⁻¹ ∫ ∫ F w x ^ 2 dν(w) dP(x) ≤ C / k`.

The set of the `ω` with some `wᵢ ∈ N` is a null set, so some `ω` outside of it has a value of at
most the mean. -/
theorem exists_le_integral_sq_of_mean
    (ν : Measure Ω_w) [IsProbabilityMeasure ν] (P : Measure Ω_x) [IsFiniteMeasure P]
    (F : Ω_w → Ω_x → ℝ) (f : Ω_x → ℝ)
    (hF_meas : Measurable (Function.uncurry F))
    (hF_L2 : ∀ w, MemLp (F w) 2 P)
    (hmean : ∀ x, ∫ w, F w x ∂ν = f x)
    {C : ℝ} (hC : ∀ᵐ w ∂ν, ∫ x, F w x ^ 2 ∂P ≤ C)
    {N : Set Ω_w} (hN : ν N = 0)
    {k : ℕ} (hk : 0 < k) :
    ∃ w : Fin k → Ω_w, (∀ i, w i ∉ N) ∧
      ∫ x, (f x - (1 / k : ℝ) * ∑ i, F (w i) x) ^ 2 ∂P ≤ C / k := by
  have hF := memLp_uncurry_of_integral_sq_le hF_meas hF_L2 hC
  have hf := L2_mean_of_L2 ν P F f hF_meas hF_L2 hmean hC
  have hFi (i : Fin k) : MemLp (fun p : (Fin k → Ω_w) × Ω_x => F (p.1 i) p.2) 2
      ((Measure.pi fun _ => ν).prod P) :=
    hF.comp_measurePreserving ((measurePreserving_eval (fun _ : Fin k => ν) i).prod (.id P))
  have hG : Integrable (fun p : (Fin k → Ω_w) × Ω_x =>
      (f p.2 - (1 / k : ℝ) * ∑ i, F (p.1 i) p.2) ^ 2) ((Measure.pi fun _ => ν).prod P) :=
    ((hf.comp_snd _).sub ((memLp_finsetSum _ fun i _ => hFi i).const_mul _)).integrable_sq
  have hmean_le : ∫ ω : Fin k → Ω_w, ∫ x, (f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2 ∂P
      ∂(Measure.pi fun _ => ν) ≤ C / k := by
    have hF2 : Integrable (Function.uncurry fun w x => F w x ^ 2) (ν.prod P) := hF.integrable_sq
    calc _ = ∫ x, ∫ ω : Fin k → Ω_w, (f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2
          ∂(Measure.pi fun _ => ν) ∂P := integral_integral_swap hG
      _ ≤ ∫ x, (∫ w, F w x ^ 2 ∂ν) / k ∂P := by
        refine integral_mono_ae hG.integral_prod_right (hF2.integral_prod_right.div_const _) ?_
        filter_upwards [hF2.prod_left_ae] with x hx
        have hsec : Measurable fun w => F w x := hF_meas.comp measurable_prodMk_right
        exact pointwise_maurey_bound ν F f x
          ((memLp_two_iff_integrable_sq hsec.aestronglyMeasurable).2 hx) hsec (hmean x) hk
      _ = (∫ w, ∫ x, F w x ^ 2 ∂P ∂ν) / k := by
        rw [integral_div, integral_integral_swap hF2]
      _ ≤ C / k := by
        gcongr
        simpa using integral_mono_ae hF2.integral_prod_left (integrable_const C) hC
  have hnull : (Measure.pi fun _ : Fin k => ν) (⋃ i, (fun ω => ω i) ⁻¹' N) = 0 :=
    measure_iUnion_null fun i =>
      (measurePreserving_eval _ i).quasiMeasurePreserving.preimage_null hN
  obtain ⟨w, hw, hle⟩ := exists_notMem_null_le_integral hG.integral_prod_left hnull
  exact ⟨w, fun i hi => hw (Set.mem_iUnion.2 ⟨i, hi⟩), hle.trans hmean_le⟩

end L2Maurey

end Approximation.Sampling

end
