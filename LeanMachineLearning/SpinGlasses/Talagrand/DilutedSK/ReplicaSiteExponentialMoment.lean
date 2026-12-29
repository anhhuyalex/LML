/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsSiteExponentialMoment
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaOverlapFluctuation
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SiteExponentialMoment
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Update
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Model
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsSiteDensity
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureState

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

omit [DecidableEq κ] in
/-- The energy of the replicas tilted by `x N R` is at most `x N D ^ n`, for `θ ≤ 0`, `x ≥ 0` and
`|f_l| ≤ D`. -/
theorem sum_dilutedEnergy_add_mul_sum_prod_le {T : Type*} {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ}
    (hθ0 : ∀ t s, θ t s ≤ 0) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) {f : κ → ℝ → ℝ} {D : ℝ} (hb : ∀ l x, |f l x| ≤ D)
    {x : ℝ} (hx : 0 ≤ x) (σ : ι → κ → ℝ) :
    ∑ l, dilutedEnergy p θ r t (fun j => σ j l) + x * ∑ i, ∏ m, f m (σ i m) ≤
      x * (Fintype.card ι * D ^ Fintype.card κ) :=
  (add_le_add (sum_nonpos fun _ _ => dilutedEnergy_nonpos hθ0 r t _)
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Finset.abs_sum_le_card_mul_of_abs_le _
      fun _ => univ.abs_prod_le_pow_card fun _ _ => hb _ _)) hx)).trans_eq (zero_add _)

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
  obtain ⟨K, hK0, hK⟩ := exists_integral_exp_mul_abs_pi_pi_tilted_le.{u1, u2} hw ha
  refine ⟨K, hK0, fun ι κ T _ _ _ p θ hA hθ0 r t f D hb hL x hx i l => ?_⟩
  have hD (m : κ) : 0 ≤ D := (abs_nonneg _).trans (hb m 0)
  have hθm (t : T) : Measurable (θ t) := (continuous_of_abs_sub_le_mul_sum_dist (hA t)).measurable
  have hfm (m : κ) : Measurable (f m) := (LipschitzWith.of_dist_le_mul (K := D.toNNReal)
    fun a b => by simpa [Real.dist_eq, hD m] using hL m a b).continuous.measurable
  have hE (r) (t) : Measurable fun σ : ι → κ → ℝ => ∑ l', dilutedEnergy p θ r t fun j => σ j l' :=
    Finset.measurable_sum _ fun l' _ => (measurable_dilutedEnergy p hθm r t).comp (by fun_prop)
  refine hK ι κ i l ((hE r t).add (by fun_prop))
    (sum_dilutedEnergy_add_mul_sum_prod_le hθ0 r t hb hx)
    (by have := pow_card_nonneg_of_abs_le hb; positivity) fun σ y z => ?_
  have h1 := sum_apply_update_update_sub (dilutedEnergy p θ r t) σ i l z y
  have h2 := (le_abs_self _).trans
      (abs_dilutedEnergy_update_sub_le p hA r t (fun j => σ j l) i y z)
  have h3 := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_sum_prod_update_sub_le hb hL σ i l y z)) hx
  rw [Real.dist_eq] at h2
  simp only [Pi.add_apply]
  linarith

end SpinGlasses
