/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Adaptive linear observations of a standard Gaussian vector

Observe a standard Gaussian vector `x ∈ E` through blocks `y k = (T k)† x`, where the operator
`T k : F →L E` is chosen from the previous observations `y j`, `j < k`, each `T k` is a partial
isometry and different blocks have orthogonal ranges. Then the observations have the same law as
`(T k)† (T k) (g k)` with independent standard Gaussian vectors `g k`. Nothing is assumed about the
unobserved directions. This is the conditioning step behind state evolution for approximate message
passing.

The proof realises `x` as `∑ k, T k (g k) + (1 - ∑ k, T k (T k)†) z` with an independent standard
Gaussian `z`, and computes its characteristic function: with `a k = (T k)† t`, the product of the
factors `exp (i ⟪a k, g k⟫ + ‖a k‖² / 2)` has mean one.

## Main results

* `MeasureTheory.integral_prod_eq_one_of_predictable`: a product of adapted factors of
  conditional mean one has mean one.
* `ProbabilityTheory.map_adaptive_observation_stdGaussian`.

## References

* E. Bolthausen, *An iterative construction of solutions of the TAP equations for the
  Sherrington-Kirkpatrick model*, Comm. Math. Phys. 325 (2014).
* M. Bayati and A. Montanari, *The dynamics of message passing on dense graphs*, IEEE Trans.
  Inform. Theory 57 (2011), Lemma 10.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex
open scoped RealInnerProductSpace

namespace MeasureTheory

/-- **A product of adapted factors of conditional mean one has mean one.** Over independent
coordinates, let `f k` depend only on the coordinates `j ≤ k` and have mean one in coordinate `k`
for every value of the other coordinates. -/
theorem integral_prod_eq_one_of_predictable {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ} (f : Fin n → (Fin n → X) → 𝕜)
    (hf : ∀ k, Measurable (f k)) {C : ℝ} (hC : ∀ k x, ‖f k x‖ ≤ C)
    (hdep : ∀ k (x x' : Fin n → X), (∀ j ≤ k, x j = x' j) → f k x = f k x')
    (h1 : ∀ k x, ∫ y, f k (Function.update x k y) ∂μ = 1) :
    ∫ x, ∏ k, f k x ∂Measure.pi (fun _ : Fin n => μ) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : Nonempty X := nonempty_of_isProbabilityMeasure μ
    obtain ⟨x₀⟩ := this
    set g : Fin n → (Fin n → X) → 𝕜 := fun k x => f k.castSucc (Fin.snoc x x₀) with hg
    have hsnoc : Measurable fun p : X × (Fin n → X) => (Fin.snoc p.2 p.1 : Fin (n + 1) → X) := by
      refine Measurable.of_eval fun i => ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using measurable_fst
      · simp only [Fin.snoc_castSucc]
        exact (measurable_pi_apply j).comp measurable_snd
    have hsplit (y : X) (x : Fin n → X) :
        ∏ k, f k (Fin.snoc x y) = (∏ k, g k x) * f (Fin.last n) (Fin.snoc x y) := by
      rw [Fin.prod_univ_castSucc]
      refine congrArg (· * _) (Finset.prod_congr rfl fun k _ => hdep _ _ _ fun j hj => ?_)
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2
        (ne_of_lt (lt_of_le_of_lt hj (Fin.castSucc_lt_last k)))
      simp only [Fin.snoc_castSucc]
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)).symm _
    have hint : Integrable (fun p : X × (Fin n → X) => ∏ k, f k (Fin.snoc p.2 p.1))
        (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
      refine .of_bound (Finset.measurable_prod _ fun k _ =>
        (hf k).comp hsnoc).aestronglyMeasurable (∏ _k : Fin (n + 1), C) (.of_forall fun p => ?_)
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => hC _ _
    rw [← hmp.integral_comp']
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_last']
    rw [integral_prod_symm _ hint]
    have hinner (x : Fin n → X) : ∫ y, ∏ k, f k (Fin.snoc x y) ∂μ = ∏ k, g k x := by
      simp only [hsplit, integral_const_mul]
      have h := h1 (Fin.last n) (Fin.snoc x x₀)
      simp only [Fin.update_snoc_last] at h
      rw [h, mul_one]
    simp only [hinner]
    refine ih g (fun k => ?_) (fun k x => hC _ _) (fun k x x' h => ?_) (fun k x => ?_)
    · exact (hf _).comp (hsnoc.comp (measurable_const.prodMk measurable_id))
    · refine hdep _ _ _ fun j hj => ?_
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2
        (ne_of_lt (lt_of_le_of_lt hj (Fin.castSucc_lt_last k)))
      simp only [Fin.snoc_castSucc]
      exact h i (Fin.castSucc_le_castSucc_iff.1 hj)
    · have h := h1 k.castSucc (Fin.snoc x x₀)
      simpa only [hg, Fin.snoc_update] using h

end MeasureTheory

namespace ProbabilityTheory

open ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {K : ℕ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
/-- Parseval for partial isometries with orthogonal ranges: the squared norm splits into the
observed blocks and the remainder. -/
private theorem norm_sq_eq_sum_add {T : Fin K → F →L[ℝ] E}
    (hpi : ∀ k y, (adjoint (T k)) (T k ((adjoint (T k)) y)) = (adjoint (T k)) y)
    (horth : ∀ j k, j ≠ k → ∀ v, (adjoint (T j)) (T k v) = 0) (t : E) :
    ‖t‖ ^ 2 = ∑ k, ‖(adjoint (T k)) t‖ ^ 2 + ‖t - ∑ k, T k ((adjoint (T k)) t)‖ ^ 2 := by
  set p := ∑ k, T k ((adjoint (T k)) t) with hp
  have hself (k : Fin K) : ⟪T k ((adjoint (T k)) t), T k ((adjoint (T k)) t)⟫ = ‖(adjoint (T k))
      t‖ ^ 2 := by
    rw [← adjoint_inner_right, hpi, real_inner_self_eq_norm_sq]
  have htp : ⟪t, p⟫ = ∑ k, ‖(adjoint (T k)) t‖ ^ 2 := by
    rw [hp, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← adjoint_inner_left, real_inner_self_eq_norm_sq]
  have hpp : ‖p‖ ^ 2 = ∑ k, ‖(adjoint (T k)) t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hp, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum, Finset.sum_eq_single j (fun k _ hk => ?_) (by simp), hself]
    rw [← adjoint_inner_right, horth j k hk.symm, inner_zero_right]
  rw [norm_sub_sq_real, htp, hpp]
  ring

omit [MeasurableSpace F] [BorelSpace F] in
/-- The average over the unobserved directions. -/
private theorem integral_exp_inner_completion_noise {T : Fin K → F →L[ℝ] E}
    (hpi : ∀ k y, (adjoint (T k)) (T k ((adjoint (T k)) y)) = (adjoint (T k)) y)
    (horth : ∀ j k, j ≠ k → ∀ v, (adjoint (T j)) (T k v) = 0) (g : Fin K → F) (t : E) :
    ∫ z, cexp (⟪(∑ k, T k (g k)) + (z - ∑ k, T k ((adjoint (T k)) z)), t⟫ * I) ∂stdGaussian E =
      cexp (-(‖t‖ : ℂ) ^ 2 / 2) *
        ∏ k, cexp (⟪g k, (adjoint (T k)) t⟫ * I + (‖(adjoint (T k)) t‖ : ℂ) ^ 2 / 2) := by
  have hsplit (z : E) : ⟪(∑ k, T k (g k)) + (z - ∑ k, T k ((adjoint (T k)) z)), t⟫ =
      ∑ k, ⟪g k, (adjoint (T k)) t⟫ + ⟪z, t - ∑ k, T k ((adjoint (T k)) t)⟫ := by
    have hsym (k : Fin K) : ⟪T k ((adjoint (T k)) z), t⟫ = ⟪z, T k ((adjoint (T k)) t)⟫ := by
      rw [← adjoint_inner_right, adjoint_inner_left]
    simp only [inner_add_left, inner_sub_left, inner_sub_right, sum_inner, inner_sum, hsym,
      adjoint_inner_right]
  have hchar : ∫ z, cexp (⟪z, t - ∑ k, T k ((adjoint (T k)) t)⟫ * I) ∂stdGaussian E =
      cexp (-(‖t - ∑ k, T k ((adjoint (T k)) t)‖ : ℂ) ^ 2 / 2) := by
    rw [← charFun_apply, charFun_stdGaussian]
  have hn : (‖t‖ : ℂ) ^ 2 = ∑ k, (‖(adjoint (T k)) t‖ : ℂ) ^ 2 +
      (‖t - ∑ k, T k ((adjoint (T k)) t)‖ : ℂ) ^ 2 := by
    exact_mod_cast norm_sq_eq_sum_add hpi horth t
  simp only [hsplit, Complex.ofReal_add, add_mul, Complex.exp_add, integral_const_mul]
  rw [hchar, ← Complex.exp_add, Finset.prod_congr rfl fun k _ => (Complex.exp_add _ _).symm,
    ← Complex.exp_sum, ← Complex.exp_add]
  refine congrArg cexp ?_
  rw [hn, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
  push_cast
  ring

variable {T : Fin K → (Fin K → F) → F →L[ℝ] E}

/-- The characteristic function of the completed vector. -/
private theorem integral_exp_inner_completion (hT : ∀ k, Measurable (T k))
    (hpi : ∀ k y v, (adjoint (T k y)) (T k y ((adjoint (T k y)) v)) = (adjoint (T k y)) v)
    (horth : ∀ y j k, j ≠ k → ∀ v, (adjoint (T j y)) (T k y v) = 0)
    (hdep : ∀ k (y y' : Fin K → F), (∀ j < k, y j = y' j) → T k y = T k y')
    {Z : (Fin K → F) → Fin K → F} (hZ : Measurable Z)
    (hZg : ∀ g k, Z g k = (adjoint (T k (Z g))) (T k (Z g) (g k))) (t : E) :
    ∫ g, ∫ z, cexp (⟪(∑ k, T k (Z g) (g k)) + (z - ∑ k, T k (Z g) ((adjoint (T k (Z g))) z)), t⟫
        * I)
        ∂stdGaussian E ∂Measure.pi (fun _ : Fin K => stdGaussian F) =
      cexp (-(‖t‖ : ℂ) ^ 2 / 2) := by
  set a := fun (k : Fin K) (g : Fin K → F) => (adjoint (T k (Z g))) t with ha
  set f := fun (k : Fin K) (g : Fin K → F) =>
    cexp (⟪g k, a k g⟫ * I + (‖a k g‖ : ℂ) ^ 2 / 2) with hf
  have hZdep (g g' : Fin K → F) (k : Fin K) (h : ∀ j < k, g j = g' j) :
      ∀ j < k, Z g j = Z g' j := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hj
      have hTj : T j (Z g) = T j (Z g') := hdep j _ _ fun i hi => ih i hi (hi.trans hj)
      rw [hZg g, hZg g', hTj, h j hj]
  have haupd (g g' : Fin K → F) (k : Fin K) (h : ∀ j < k, g j = g' j) : a k g = a k g' := by
    simp only [ha, hdep k _ _ (hZdep g g' k h)]
  have hout (g : Fin K → F) (s : Finset (Fin K)) : ∫ z, cexp (⟪(∑ k, T k (Z g) (g k)) +
        (z - ∑ k, T k (Z g) ((adjoint (T k (Z g))) z)), t⟫ * I) ∂stdGaussian E =
      cexp (-(‖t‖ : ℂ) ^ 2 / 2) * ∏ k, f k g := by
    exact integral_exp_inner_completion_noise (fun k => hpi k (Z g)) (fun j k => horth (Z g) j k)
      g t
  simp only [hout _ ∅, integral_const_mul]
  have hfm (k : Fin K) : Measurable (f k) := by
    have ham : Measurable (a k) := by
      have : Measurable fun g => (adjoint (T k (Z g))) :=
        (adjoint (𝕜 := ℝ) (E := F) (F := E)).continuous.measurable.comp ((hT k).comp hZ)
      exact (show Measurable fun A : E →L[ℝ] F => A t by fun_prop).comp this
    have h1 : Measurable fun g : Fin K → F => ⟪g k, a k g⟫ := (measurable_pi_apply k).inner ham
    fun_prop
  have hle (k : Fin K) (g : Fin K → F) : ‖a k g‖ ^ 2 ≤ ‖t‖ ^ 2 := by
    rw [norm_sq_eq_sum_add (fun k => hpi k (Z g)) (fun j k => horth (Z g) j k) t]
    exact le_add_of_le_of_nonneg (Finset.single_le_sum (f := fun k => ‖a k g‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)) (sq_nonneg _)
  have hbound (k : Fin K) (g : Fin K → F) : ‖f k g‖ ≤ Real.exp (‖t‖ ^ 2 / 2) := by
    have hre : (⟪g k, a k g⟫ * I + (‖a k g‖ : ℂ) ^ 2 / 2 : ℂ).re = ‖a k g‖ ^ 2 / 2 := by
      norm_cast
      simp [-Complex.ofReal_pow]
    rw [hf]
    dsimp only
    rw [norm_exp, hre]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hle k g) zero_le_two)
  rw [integral_prod_eq_one_of_predictable _ f hfm hbound (fun k g g' h => ?_) fun k g => ?_,
    mul_one]
  · simp only [hf, haupd g g' k fun j hj => h j hj.le, h k le_rfl]
  · have hak (y : F) : a k (Function.update g k y) = a k g :=
      haupd _ _ k fun j hj => Function.update_of_ne hj.ne _ _
    simp only [hf, hak, Function.update_self, Complex.exp_add, integral_mul_const]
    rw [← charFun_apply, charFun_stdGaussian, ← Complex.exp_add]
    ring_nf
    exact Complex.exp_zero

/-- The vector of `E` built from the block innovations `g` along the adapted operators, completed
by an independent vector in the unobserved directions, is standard Gaussian. -/
private theorem measurePreserving_completion (hT : ∀ k, Measurable (T k))
    (hpi : ∀ k y v, (adjoint (T k y)) (T k y ((adjoint (T k y)) v)) = (adjoint (T k y)) v)
    (horth : ∀ y j k, j ≠ k → ∀ v, (adjoint (T j y)) (T k y v) = 0)
    (hdep : ∀ k (y y' : Fin K → F), (∀ j < k, y j = y' j) → T k y = T k y')
    {Z : (Fin K → F) → Fin K → F} (hZ : Measurable Z)
    (hZg : ∀ g k, Z g k = (adjoint (T k (Z g))) (T k (Z g) (g k))) :
    MeasurePreserving (fun p : (Fin K → F) × E => (∑ k, T k (Z p.1) (p.1 k)) +
        (p.2 - ∑ k, T k (Z p.1) ((adjoint (T k (Z p.1))) p.2)))
      ((Measure.pi fun _ : Fin K => stdGaussian F).prod (stdGaussian E)) (stdGaussian E) := by
  set X := fun p : (Fin K → F) × E => (∑ k, T k (Z p.1) (p.1 k)) +
    (p.2 - ∑ k, T k (Z p.1) ((adjoint (T k (Z p.1))) p.2)) with hX
  have hTZ (k : Fin K) : Measurable fun g => T k (Z g) := (hT k).comp hZ
  have hadj (k : Fin K) : Measurable fun g => (adjoint (T k (Z g))) :=
    (adjoint (𝕜 := ℝ) (E := F) (F := E)).continuous.measurable.comp (hTZ k)
  have happ : Measurable fun q : (F →L[ℝ] E) × F => q.1 q.2 :=
    (continuous_fst.clm_apply continuous_snd).measurable
  have happ' : Measurable fun q : (E →L[ℝ] F) × E => q.1 q.2 :=
    (continuous_fst.clm_apply continuous_snd).measurable
  have hXm : Measurable X := by
    have h1 (k : Fin K) : Measurable fun p : (Fin K → F) × E => T k (Z p.1) (p.1 k) :=
      happ.comp (((hTZ k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_fst))
    have h2 (k : Fin K) : Measurable fun p : (Fin K → F) × E =>
        T k (Z p.1) ((adjoint (T k (Z p.1))) p.2) :=
      happ.comp (((hTZ k).comp measurable_fst).prodMk
        (happ'.comp (((hadj k).comp measurable_fst).prodMk measurable_snd)))
    exact (Finset.measurable_sum _ fun k _ => h1 k).add
      (measurable_snd.sub (Finset.measurable_sum _ fun k _ => h2 k))
  refine ⟨hXm, Measure.ext_of_charFun (funext fun t => ?_)⟩
  rw [charFun_apply, charFun_stdGaussian, integral_map hXm.aemeasurable (by fun_prop),
    integral_prod _ (.of_bound (by fun_prop) 1 (.of_forall fun p => by
      rw [Complex.norm_exp_ofReal_mul_I]))]
  exact integral_exp_inner_completion hT hpi horth hdep hZ hZg t

/-- **Adaptive linear observations of a standard Gaussian.** Let `Y x` collect the observations
`(adjoint (T k (Y x))) x` of `x` and `Z g` the vectors `(adjoint (T k (Z g))) (T k (Z g) (g k))`.
    If `T k y` only
depends on `y j`, `j < k`, is a partial isometry, and different blocks have orthogonal ranges,
then `Y` under the standard Gaussian of `E` and `Z` under independent standard Gaussians of `F`
have the same law. -/
theorem map_adaptive_observation_stdGaussian (hT : ∀ k, Measurable (T k))
    (hpi : ∀ k y v, (adjoint (T k y)) (T k y ((adjoint (T k y)) v)) = (adjoint (T k y)) v)
    (horth : ∀ y j k, j ≠ k → ∀ v, (adjoint (T j y)) (T k y v) = 0)
    (hdep : ∀ k (y y' : Fin K → F), (∀ j < k, y j = y' j) → T k y = T k y')
    {Y : E → Fin K → F} (hY : Measurable Y) (hYx : ∀ x k, Y x k = (adjoint (T k (Y x))) x)
    {Z : (Fin K → F) → Fin K → F} (hZ : Measurable Z)
    (hZg : ∀ g k, Z g k = (adjoint (T k (Z g))) (T k (Z g) (g k))) :
    (stdGaussian E).map Y = (Measure.pi fun _ : Fin K => stdGaussian F).map Z := by
  have h := measurePreserving_completion hT hpi horth hdep hZ hZg
  set X := fun p : (Fin K → F) × E => (∑ k, T k (Z p.1) (p.1 k)) +
    (p.2 - ∑ k, T k (Z p.1) ((adjoint (T k (Z p.1))) p.2)) with hX
  have hinv (p : (Fin K → F) × E) : Y (X p) = Z p.1 := by
    funext k
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      have hk : T k (Y (X p)) = T k (Z p.1) := hdep k _ _ ih
      have hcross (j : Fin K) (hj : j ≠ k) (v : F) : (adjoint (T k (Z p.1))) (T j (Z p.1) v) = 0 :=
        horth _ k j hj.symm v
      rw [hYx, hk, hX]
      simp only [map_add, map_sub, map_sum]
      rw [Finset.sum_eq_single k (fun j _ hj => hcross j hj _) (by simp),
        Finset.sum_eq_single k (fun j _ hj => hcross j hj _) (by simp), hpi, sub_self, add_zero,
        ← hZg]
  have hfst : MeasurePreserving Prod.fst
      ((Measure.pi fun _ : Fin K => stdGaussian F).prod (stdGaussian E))
      (Measure.pi fun _ : Fin K => stdGaussian F) := measurePreserving_fst
  have hcomp : Y ∘ X = Z ∘ Prod.fst := funext hinv
  rw [← h.map_eq, Measure.map_map hY h.measurable, hcomp,
    ← Measure.map_map hZ measurable_fst, hfst.map_eq]

end ProbabilityTheory
