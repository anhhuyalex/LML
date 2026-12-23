/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsSiteExponentialMoment
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaOverlapFluctuation
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SiteExponentialMoment
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# One-site moments of the replica Gibbs measure tilted by the overlap

For the Gibbs measure of the `n` replicas of the diluted model with the Gaussian reference measure
`𝒩(0, w)`, tilted by `x N R = x ∑_i ∏_l f_l (σ i l)`, changing one spin `σ i l` moves the energy
by at most `(A r_i + x D ^ n) |y - x|` (`r_i` the number of terms through `i`, `A` the Lipschitz
constant (6.173) of the terms, `D` the bound of the `f_l` and of their Lipschitz constants), so the
density of the law of `σ i l` is log-Lipschitz and `⟨exp (a |σ i l|)⟩ ≤ K exp (K (A r_i + x D ^ n))`
(`exists_integral_exp_mul_abs_replica_tilted_le`). This is the proof of Talagrand's Lemma 6.7.3
repeated for the tilted measure at the end of the proof of Lemma 6.7.7 ("copying the proof of
Lemma 6.7.3", source line 15445).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

universe u1 u2 u3

namespace SpinGlasses

variable {ι : Type u1} {κ : Type u2} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

/-- Changing the replica `l` of the site `i` from `x` to `y` changes the overlap sum
`∑_i ∏_m f_m (σ i m)` by at most `D ^ n |y - x|`. -/
theorem abs_sum_prod_update_sub_le {f : κ → ℝ → ℝ} {D : ℝ} (hb : ∀ l x, |f l x| ≤ D)
    (hL : ∀ l x y, |f l x - f l y| ≤ D * |x - y|) (σ : ι → κ → ℝ) (i : ι) (l : κ) (x y : ℝ) :
    |∑ i', ∏ m, f m (Function.update σ i (Function.update (σ i) l y) i' m) -
      ∑ i', ∏ m, f m (Function.update σ i (Function.update (σ i) l x) i' m)| ≤
      D ^ Fintype.card κ * |y - x| := by
  classical
  have hD : 0 ≤ D := (abs_nonneg _).trans (hb l 0)
  have hn : Fintype.card κ - 1 + 1 = Fintype.card κ :=
    Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨l⟩)
  rw [← sum_sub_distrib, sum_eq_single i]
  · simp only [Function.update_self]
    simp only [← Real.norm_eq_abs]
    refine (TauCeti.norm_prod_sub_prod_le_pow_mul_sum_norm_sub univ
      (fun m _ => by simpa only [Real.norm_eq_abs] using hb m _)
      (fun m _ => by simpa only [Real.norm_eq_abs] using hb m _)).trans ?_
    simp only [Real.norm_eq_abs]
    rw [card_univ, sum_eq_single l]
    · simp only [Function.update_self]
      calc D ^ (Fintype.card κ - 1) * |f l y - f l x| ≤ D ^ (Fintype.card κ - 1) * (D * |y - x|) :=
            mul_le_mul_of_nonneg_left (hL l y x) (pow_nonneg hD _)
        _ = D ^ Fintype.card κ * |y - x| := by rw [← mul_assoc, ← pow_succ, hn]
    · intro m _ hm
      simp [Function.update_of_ne hm]
    · simp
  · intro i' _ hi'
    simp [Function.update_of_ne hi']
  · simp

/-- **One-site exponential moment of the replica Gibbs measure tilted by `x N R`.** There is `K`
depending only on `w`, `A` and `a` (not on the type of sites, replicas or marks) such that for every
realization of the disorder, every `x ≥ 0` and every site `i` and replica `l`,
`⟨exp (a |σ i l|)⟩ ≤ K exp (K (A r_i + x D ^ n))`, `r_i` the number of terms through `i`. -/
theorem exists_integral_exp_mul_abs_replica_tilted_le {w : ℝ≥0} (hw : w ≠ 0) (A : ℝ≥0) {a : ℝ}
    (ha : 0 ≤ a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type u1) (κ : Type u2) (T : Type u3) [Fintype ι] [LinearOrder ι]
      [Fintype κ] (p : ℕ) {θ : T → (Fin p → ℝ) → ℝ},
      (∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j)) →
      (∀ t s, θ t s ≤ 0) → ∀ (r : {I : Finset ι // I.card = p} → ℕ)
      (t : {I : Finset ι // I.card = p} → ℕ → T) (f : κ → ℝ → ℝ) {D : ℝ}, (∀ l x, |f l x| ≤ D) →
      (∀ l x y, |f l x - f l y| ≤ D * |x - y|) → ∀ {x : ℝ}, 0 ≤ x → ∀ (i : ι) (l : κ),
      Integrable (fun σ => exp (a * |σ i l|)) ((Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
          gaussianReal 0 w).tilted (fun σ => ∑ l', dilutedEnergy p θ r t (fun j => σ j l') +
            x * ∑ i', ∏ m, f m (σ i' m))) ∧
      ∫ σ, exp (a * |σ i l|) ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
          gaussianReal 0 w).tilted (fun σ => ∑ l', dilutedEnergy p θ r t (fun j => σ j l') +
            x * ∑ i', ∏ m, f m (σ i' m)) ≤
        K * exp (K * (A * (∑ I with i ∈ I.val, (r I : ℝ)) + x * D ^ Fintype.card κ)) := by
  classical
  obtain ⟨K, hK0, hK⟩ := exists_integral_exp_mul_abs_pi_tilted_le.{max u1 u2} hw ha
  refine ⟨K, hK0, fun ι κ T _ _ _ p θ hA hθ0 r t f D hb hL x hx i l => ?_⟩
  set e := MeasurableEquiv.curry ι κ ℝ with he
  set U : (ι → κ → ℝ) → ℝ := fun σ => ∑ l', dilutedEnergy p θ r t (fun j => σ j l') +
    x * ∑ i', ∏ m, f m (σ i' m) with hU
  have hcurry : ∀ (τ : ι × κ → ℝ) (y : ℝ), e (Function.update τ (i, l) y) =
      Function.update (e τ) i (Function.update (e τ i) l y) := by
    intro τ y
    funext i' m
    by_cases h1 : i' = i
    · subst h1
      by_cases h2 : m = l
      · subst h2; simp [he, MeasurableEquiv.curry]
      · simp [he, MeasurableEquiv.curry, h2, Function.update_of_ne]
    · simp [he, MeasurableEquiv.curry, h1, Function.update_of_ne]
  have hθm : ∀ t, Measurable (θ t) := fun t =>
    (continuous_of_abs_sub_le_mul_sum_dist (hA t)).measurable
  have hfm : ∀ m, Measurable (f m) := fun m => by
    have hD : 0 ≤ D := (abs_nonneg _).trans (hb m 0)
    have : LipschitzWith D.toNNReal (f m) := LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hD]; exact hL m a b
    exact this.continuous.measurable
  have hUm : Measurable U := by
    refine (Finset.measurable_sum _ fun l' _ => (measurable_dilutedEnergy p hθm r t).comp
      (measurable_pi_iff.2 fun j => (measurable_pi_apply l').comp (measurable_pi_apply j))).add
      (measurable_const.mul (Finset.measurable_sum _ fun i' _ => Finset.measurable_prod _
        fun m _ => (hfm m).comp ((measurable_pi_apply m).comp (measurable_pi_apply i'))))
  have hE0 : ∀ σ' : ι → ℝ, dilutedEnergy p θ r t σ' ≤ 0 := fun σ' =>
    Finset.sum_nonpos fun I _ => Finset.sum_nonpos fun k _ => hθ0 _ _
  have hU0 : ∀ σ, U σ ≤ x * (Fintype.card ι * D ^ Fintype.card κ) := fun σ => by
    have h0 : ∑ l', dilutedEnergy p θ r t (fun j => σ j l') ≤ 0 :=
      Finset.sum_nonpos fun l' _ => hE0 _
    have h1 : x * ∑ i', ∏ m, f m (σ i' m) ≤ x * (Fintype.card ι * D ^ Fintype.card κ) := by
      refine mul_le_mul_of_nonneg_left ?_ hx
      calc ∑ i', ∏ m, f m (σ i' m) ≤ ∑ i' : ι, |∏ m, f m (σ i' m)| :=
          Finset.sum_le_sum fun _ _ => le_abs_self _
        _ ≤ ∑ _i' : ι, D ^ Fintype.card κ :=
          Finset.sum_le_sum fun i' _ => Finset.univ.abs_prod_le_pow_card fun l _ => hb l _
        _ = _ := by simp
    exact add_le_add h0 h1 |>.trans_eq (zero_add _)
  have hmap : ((Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted U).map
      e.symm = (Measure.pi fun _ : ι × κ => gaussianReal 0 w).tilted (U ∘ e) := by
    have := map_tilted_measurableEquiv e.symm
      (measurePreserving_curry_symm (fun (_ : ι) (_ : κ) => gaussianReal 0 (w : ℝ≥0))) (e := U)
    simpa using this
  have hint : ∫ σ, exp (a * |σ i l|) ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
        gaussianReal 0 w).tilted U =
      ∫ τ, exp (a * |τ (i, l)|) ∂(Measure.pi fun _ : ι × κ => gaussianReal 0 w).tilted (U ∘ e) := by
    rw [← hmap, integral_map_equiv]
    simp [he, MeasurableEquiv.curry]
  have hintg : Integrable (fun σ => exp (a * |σ i l|)) ((Measure.pi fun _ : ι =>
      Measure.pi fun _ : κ => gaussianReal 0 w).tilted U) ↔
      Integrable (fun τ : ι × κ → ℝ => exp (a * |τ (i, l)|))
        ((Measure.pi fun _ : ι × κ => gaussianReal 0 w).tilted (U ∘ e)) := by
    rw [← hmap, integrable_map_equiv]
    simp only [he, MeasurableEquiv.curry, MeasurableEquiv.symm_mk]
    exact Iff.rfl
  set sr : ℝ := ∑ I with i ∈ I.val, (r I : ℝ) with hsr
  have hsr0 : 0 ≤ sr := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hDn : 0 ≤ D ^ Fintype.card κ := pow_card_nonneg_of_abs_le hb
  have hpair : ∀ (τ : ι × κ → ℝ) (y z : ℝ),
      U (e (Function.update τ (i, l) y)) ≤ U (e (Function.update τ (i, l) z)) +
        (A * sr + x * D ^ Fintype.card κ) * |y - z| := by
    intro τ y z
    rw [hcurry, hcurry]
    set σ := e τ with hσ
    have hrep : ∀ (v : ℝ) (l' : κ),
        (fun j => Function.update σ i (Function.update (σ i) l v) j l') =
        if l' = l then Function.update (fun j => σ j l) i v else fun j => σ j l' := by
      intro v l'
      funext j
      by_cases h1 : j = i
      · subst h1
        by_cases h2 : l' = l
        · subst h2; simp
        · simp [h2]
      · by_cases h2 : l' = l <;> simp [h1, h2]
    have hE : ∑ l', dilutedEnergy p θ r t
          (fun j => Function.update σ i (Function.update (σ i) l y) j l') -
        ∑ l', dilutedEnergy p θ r t
          (fun j => Function.update σ i (Function.update (σ i) l z) j l') =
        dilutedEnergy p θ r t (Function.update (fun j => σ j l) i y) -
        dilutedEnergy p θ r t (Function.update (fun j => σ j l) i z) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single l]
      · rw [hrep, hrep]; simp
      · intro l' _ hl'
        rw [hrep, hrep]; simp [hl']
      · simp
    have h1 := (le_abs_self _).trans
      (abs_dilutedEnergy_update_sub_le p hA r t (fun j => σ j l) i z y)
    have h2 := abs_sum_prod_update_sub_le hb hL σ i l z y
    simp only [hU]
    rw [Real.dist_eq] at h1
    have h3 : x * (∑ i', ∏ m, f m (Function.update σ i (Function.update (σ i) l y) i' m)) ≤
        x * (∑ i', ∏ m, f m (Function.update σ i (Function.update (σ i) l z) i' m)) +
          x * (D ^ Fintype.card κ * |y - z|) := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hx
      have := (le_abs_self _).trans h2
      linarith
    have h4 : (A * sr + x * D ^ Fintype.card κ) * |y - z| =
        A * |y - z| * sr + x * (D ^ Fintype.card κ * |y - z|) := by ring
    rw [h4]
    linarith
  have hres := hK (ι × κ) (i, l) (hUm.comp e.measurable)
    (C := x * (Fintype.card ι * D ^ Fintype.card κ)) (fun τ => hU0 (e τ)) (by positivity)
    (fun τ a b => hpair τ b a)
  exact ⟨hintg.2 hres.1, by rw [hint]; exact hres.2⟩

end SpinGlasses
