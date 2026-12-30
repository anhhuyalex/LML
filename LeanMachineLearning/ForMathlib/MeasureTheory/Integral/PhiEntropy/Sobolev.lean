/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Product
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Symmetrization
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Modified `Φ`-Sobolev inequalities

Let `Φ` have a jointly convex Bregman divergence, and let `F` be a function of independent
variables. The `Φ`-entropy of `F` is bounded by the changes of `F` when one coordinate is changed.

## Main results

* `sub_sub_subgradient_le_mul_sq`: a quadratic bound of the Bregman divergence along a Lipschitz
  map, without derivatives.
* `HasJointlyConvexBregman.ofReal_phiEntropy_pi_le_sum_lintegral_sub_subgradient`: the bound by the
  distance, in the sense of the Bregman divergence, to functions `u i` that do not depend on the
  coordinate `i`.
* `HasJointlyConvexBregman.ofReal_phiEntropy_pi_le_sum_lintegral_mul_sub`: the bound by an
  independent copy of each coordinate, if `Φ x = x * ψ x + c` with a concave function `ψ`.
* `HasJointlyConvexBregman.ofReal_phiEntropy_pi_le_sum_lintegral_sq`: the first bound for a function
  `F = η ∘ Z`, if `η` and `Φ' ∘ η` are Lipschitz between `Z` and `u i`.
* `HasJointlyConvexBregman.ofReal_phiEntropy_pi_le_sum_lintegral_posPart_sq`: the second bound with
  the positive parts of the increments of a function `Z`.

The right sides are lower Lebesgue integrals, so that nothing has to be assumed about them.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 14.6 and 14.7.
-/

public section

open Set Filter Function MeasureTheory TauCeti
open scoped ENNReal

/-- **A quadratic bound of the Bregman divergence along a Lipschitz map.** Let `g` be a subgradient
of `Φ`, and let `η` and `g ∘ η` be Lipschitz with constants `a` and `b` on a convex set. Then the
divergence between `η v` and `η u` is at most `a * b * ‖v - u‖ ^ 2 / 2`. -/
theorem sub_sub_subgradient_le_mul_sq {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : E → ℝ} {g : E → E →L[ℝ] ℝ} {η : V → E}
    {s : Set E} {t : Set V} {a b : ℝ} (hg : ∀ x ∈ s, ∀ y ∈ s, Φ y + g y (x - y) ≤ Φ x)
    (ht : Convex ℝ t) (hs : MapsTo η t s)
    (ha : ∀ u ∈ t, ∀ v ∈ t, ‖η v - η u‖ ≤ a * ‖v - u‖)
    (hb : ∀ u ∈ t, ∀ v ∈ t, ‖g (η v) - g (η u)‖ ≤ b * ‖v - u‖) {u v : V} (hu : u ∈ t)
    (hv : v ∈ t) : Φ (η v) - Φ (η u) - g (η u) (η v - η u) ≤ a * b * ‖v - u‖ ^ 2 / 2 := by
  have hmix {u v z w : V} (hu : u ∈ t) (hv : v ∈ t) (hz : z ∈ t) (hw : w ∈ t) :
      (g (η v) - g (η u)) (η w - η z) ≤ a * b * (‖v - u‖ * ‖w - z‖) := by
    refine ((le_abs_self _).trans ((g (η v) - g (η u)).le_opNorm _)).trans ?_
    calc _ ≤ b * ‖v - u‖ * (a * ‖w - z‖) := mul_le_mul (hb u hu v hv) (ha z hz w hw)
          (norm_nonneg _) ((norm_nonneg _).trans (hb u hu v hv))
      _ = _ := by ring
  -- Bisection improves a constant `C` to `C / 2 + 1 / 4`.
  have key (n : ℕ) : ∀ u ∈ t, ∀ v ∈ t, Φ (η v) - Φ (η u) - g (η u) (η v - η u) ≤
      (1 / 2 + (1 / 2) ^ n) * (a * b * ‖v - u‖ ^ 2) := by
    induction n with
    | zero =>
      intro u hu v hv
      have h1 := hg _ (hs hu) _ (hs hv)
      have h2 := hmix hu hv hu hv
      have h3 : 0 ≤ a * b * ‖v - u‖ ^ 2 := by
        have := mul_nonneg ((norm_nonneg _).trans (ha u hu v hv))
          ((norm_nonneg _).trans (hb u hu v hv))
        linarith
      simp only [sub_apply, map_sub] at h1 h2 ⊢
      linarith
    | succ n ih =>
      intro u hu v hv
      have hm : midpoint ℝ u v ∈ t := ht.midpoint_mem hu hv
      have h1 := ih _ hu _ hm
      have h2 := ih _ hm _ hv
      have h3 := hmix hu hm hm hv
      have e1 : ‖midpoint ℝ u v - u‖ = ‖v - u‖ / 2 := by
        rw [midpoint_sub_left, norm_smul]
        norm_num
        ring
      have e2 : ‖v - midpoint ℝ u v‖ = ‖v - u‖ / 2 := by
        rw [right_sub_midpoint, norm_smul]
        norm_num
        ring
      rw [e1] at h1 h3
      rw [e2] at h2 h3
      simp only [sub_apply, map_sub] at h1 h2 h3 ⊢
      rw [pow_succ]
      linarith
  have hlim : Tendsto (fun n : ℕ => (1 / 2 + (1 / 2 : ℝ) ^ n) * (a * b * ‖v - u‖ ^ 2)) atTop
      (nhds ((1 / 2 + 0) * (a * b * ‖v - u‖ ^ 2))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_add _).mul_const _
  exact (ge_of_tendsto' hlim fun n => key n u hu v hv).trans_eq (by ring)

/-- A nondecreasing convex function is Lipschitz to the left of `w` with constant its derivative at
`w`. This gives the constants in the inequalities below. -/
theorem ConvexOn.abs_sub_le_of_monotoneOn {f : ℝ → ℝ} {I : Set ℝ} {d w : ℝ} (hf : ConvexOn ℝ I f)
    (hm : MonotoneOn f I) (hw : w ∈ I) (hd : HasDerivWithinAt f d I w) :
    ∀ u ∈ I ∩ Iic w, ∀ v ∈ I ∩ Iic w, |f v - f u| ≤ d * |v - u| := by
  intro u hu v hv
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm v]
    exact this v hv u hu (le_of_not_ge huv)
  rcases huv.eq_or_lt with rfl | huv
  · simp
  have hs : slope f u v ≤ d := by
    rcases hv.2.eq_or_lt with rfl | hvw
    · exact hf.slope_le_of_hasDerivWithinAt hu.1 hw huv hd
    · refine le_trans ?_ (hf.slope_le_of_hasDerivWithinAt hv.1 hw hvw hd)
      simpa only [slope_def_field] using hf.slope_mono_adjacent hu.1 hw huv hvw
  rw [abs_of_nonneg (sub_nonneg.2 (hm hu.1 hv.1 huv.le)), abs_of_pos (sub_pos.2 huv)]
  rwa [slope_def_field, div_le_iff₀ (sub_pos.2 huv)] at hs

/-- A nonincreasing convex function is Lipschitz to the right of `w` with constant minus its
derivative at `w`. -/
theorem ConvexOn.abs_sub_le_of_antitoneOn {f : ℝ → ℝ} {I : Set ℝ} {d w : ℝ} (hf : ConvexOn ℝ I f)
    (hm : AntitoneOn f I) (hw : w ∈ I) (hd : HasDerivWithinAt f d I w) :
    ∀ u ∈ I ∩ Ici w, ∀ v ∈ I ∩ Ici w, |f v - f u| ≤ -d * |v - u| := by
  intro u hu v hv
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm v]
    exact this v hv u hu (le_of_not_ge huv)
  rcases huv.eq_or_lt with rfl | huv
  · simp
  have hs : d ≤ slope f u v := by
    rcases (mem_Ici.1 hu.2).eq_or_lt with rfl | hwu
    · exact hf.le_slope_of_hasDerivWithinAt hw hv.1 huv hd
    · refine (hf.le_slope_of_hasDerivWithinAt hw hu.1 hwu hd).trans ?_
      simpa only [slope_def_field] using hf.slope_mono_adjacent hw hv.1 hwu huv
  rw [abs_of_nonpos (sub_nonpos.2 (hm hu.1 hv.1 huv.le)), abs_of_pos (sub_pos.2 huv)]
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 huv)] at hs
  linarith

namespace HasJointlyConvexBregman

universe u

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type u} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- Bounds of the `Φ`-entropies in the single coordinates give a bound of the `Φ`-entropy. -/
theorem ofReal_phiEntropy_pi_le_sum_lintegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Φ : E → ℝ} {s : Set E} (h : HasJointlyConvexBregman Φ s)
    {f : (∀ i, X i) → E} (hf : Integrable f (Measure.pi μ)) (hfs : ∀ᵐ x ∂Measure.pi μ, f x ∈ s)
    (hΦf : Integrable (fun x => Φ (f x)) (Measure.pi μ)) {k : ι → (∀ i, X i) → ℝ≥0∞}
    (hk : ∀ i, Measurable (k i)) (hle : ∀ i, ∀ᵐ x ∂Measure.pi μ,
      ENNReal.ofReal (phiEntropy Φ (μ i) fun y => f (update x i y)) ≤
        ∫⁻ y, k i (update x i y) ∂μ i) :
    ENNReal.ofReal (phiEntropy Φ (Measure.pi μ) f) ≤ ∑ i, ∫⁻ x, k i x ∂Measure.pi μ := by
  refine (ENNReal.ofReal_le_ofReal (h.phiEntropy_pi_le_sum_integral μ hf hfs hΦf)).trans
    ((Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le) _
      _).trans (Finset.sum_le_sum fun i _ => ?_))
  rw [← lintegral_pi_update μ (hk i) i]
  refine le_trans ?_ (lintegral_mono_ae (hle i))
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    (h.integrable_phiEntropy_update μ hf hfs hΦf i)]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    ENNReal.ofReal_toReal_le

variable {Φ g ψ : ℝ → ℝ} {s t : Set ℝ} {F : (∀ i, X i) → ℝ}

/-- **Subadditivity with functions that do not depend on one coordinate.** Let `g` be a subgradient
of `Φ`, and let `u i` take values in `s` and not depend on the coordinate `i`. Then the `Φ`-entropy
of `F` is at most the sum of the means of `Φ F - Φ (u i) - g (u i) * (F - u i)`. -/
theorem ofReal_phiEntropy_pi_le_sum_lintegral_sub_subgradient (h : HasJointlyConvexBregman Φ s)
    (hg : ∀ x ∈ s, ∀ y ∈ t, Φ y + g y * (x - y) ≤ Φ x) (hFm : Measurable F) (hFs : ∀ x, F x ∈ s)
    (hF : Integrable F (Measure.pi μ)) (hΦF : Integrable (fun x => Φ (F x)) (Measure.pi μ))
    (hΦFm : Measurable fun x => Φ (F x)) {u : ι → (∀ i, X i) → ℝ} (hut : ∀ i x, u i x ∈ t)
    (hu : ∀ i, Measurable (u i)) (hΦu : ∀ i, Measurable fun x => Φ (u i x))
    (hgu : ∀ i, Measurable fun x => g (u i x)) (hui : ∀ i x y, u i (update x i y) = u i x) :
    ENNReal.ofReal (phiEntropy Φ (Measure.pi μ) F) ≤
      ∑ i, ∫⁻ x, ENNReal.ofReal (Φ (F x) - Φ (u i x) - g (u i x) * (F x - u i x))
        ∂Measure.pi μ := by
  refine h.ofReal_phiEntropy_pi_le_sum_lintegral hF (.of_forall hFs) hΦF (fun i =>
    ((hΦFm.sub (hΦu i)).sub ((hgu i).mul (hFm.sub (hu i)))).ennreal_ofReal) fun i => ?_
  filter_upwards [(integrable_comp_update_prod μ i hF).prod_right_ae,
    (integrable_comp_update_prod μ i hΦF).prod_right_ae] with x hx hΦx
  have hm := h.convexOn.1.integral_mem h.isClosed (μ := μ i)
    (.of_forall fun y => hFs (update x i y)) hx
  have hle := phiEntropy_le_integral_sub_subgradient (Φ := Φ) (μ := μ i) (u := u i x)
    (J := g (u i x) • ContinuousLinearMap.id ℝ ℝ)
    (by simpa using hg _ hm _ (hut i x)) hx hΦx
  simp only [hui]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hle
  refine (ENNReal.ofReal_le_ofReal hle).trans_eq (ofReal_integral_eq_lintegral_ofReal
    ((hΦx.sub (integrable_const _)).sub ((hx.sub (integrable_const _)).const_mul _))
    (.of_forall fun y => ?_))
  exact sub_nonneg.2 (le_sub_iff_add_le'.2 (hg _ (hFs _) _ (hut i x)))

/-- **Subadditivity with an independent copy of each coordinate.** Let `Φ x = x * ψ x + c` with a
concave nondecreasing function `ψ` on a set `t` of nonnegative numbers. -/
theorem ofReal_phiEntropy_pi_le_sum_lintegral_mul_sub (h : HasJointlyConvexBregman Φ s) {c : ℝ}
    (hψ : ConcaveOn ℝ t ψ) (hψm : MonotoneOn ψ t) (hts : t ⊆ s) (ht : ∀ x ∈ t, 0 ≤ x)
    (hΦ : ∀ x ∈ t, Φ x = x * ψ x + c) (hFm : Measurable F) (hFt : ∀ x, F x ∈ t)
    (hF : Integrable F (Measure.pi μ)) (hΦF : Integrable (fun x => Φ (F x)) (Measure.pi μ))
    (hψF : Measurable fun x => ψ (F x)) :
    ENNReal.ofReal (phiEntropy Φ (Measure.pi μ) F) ≤
      ∑ i, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (max (F x - F (update x i y)) 0 *
        (ψ (F x) - ψ (F (update x i y)))) ∂μ i ∂Measure.pi μ := by
  have hK (i : ι) : Measurable fun q : (∀ j, X j) × X i => ENNReal.ofReal
      (max (F q.1 - F (update q.1 i q.2)) 0 * (ψ (F q.1) - ψ (F (update q.1 i q.2)))) :=
    ((((hFm.comp measurable_fst).sub (hFm.comp measurable_update')).max measurable_const).mul
      ((hψF.comp measurable_fst).sub (hψF.comp measurable_update'))).ennreal_ofReal
  refine h.ofReal_phiEntropy_pi_le_sum_lintegral hF (.of_forall fun x => hts (hFt x)) hΦF
    (fun i => (hK i).lintegral_prod_right') fun i => ?_
  filter_upwards [(integrable_comp_update_prod μ i hF).prod_right_ae,
    (integrable_comp_update_prod μ i hΦF).prod_right_ae] with x hx hΦx
  simp only [update_idem]
  exact ofReal_phiEntropy_le_lintegral_mul_sub hψ hψm ht hΦ (.of_forall fun y => hFt _) hx hΦx
    (hψF.comp (measurable_update x)).aestronglyMeasurable

/-- **The modified `Φ`-Sobolev inequality** (Boucheron, Lugosi and Massart, second part of
Theorem 14.6 and first part of Theorem 14.7), in a form without monotonicity or derivatives. Let
`Z` be a function of independent variables, let `Z' i` not depend on the coordinate `i`, and suppose
that `η` and `g ∘ η`, where `g` is a subgradient of `Φ`, are Lipschitz between `Z' i x` and `Z x`
with constants `a x` and `b x`. If `η` and `g ∘ η` are convex, these constants are the derivatives
at the larger or at the smaller end; see `ConvexOn.abs_sub_le_of_monotoneOn`. -/
theorem ofReal_phiEntropy_pi_le_sum_lintegral_sq (h : HasJointlyConvexBregman Φ s)
    (hg : ∀ x ∈ s, ∀ y ∈ s, Φ y + g y * (x - y) ≤ Φ x) {η : ℝ → ℝ} {Z : (∀ i, X i) → ℝ}
    {Z' : ι → (∀ i, X i) → ℝ} {a b : (∀ i, X i) → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hηs : MapsTo η I s) (hZI : ∀ x, Z x ∈ I) (hZI' : ∀ i x, Z' i x ∈ I)
    (hZi : ∀ i x y, Z' i (update x i y) = Z' i x) (hηZ : Measurable fun x => η (Z x))
    (hΦZ : Measurable fun x => Φ (η (Z x))) (hηZ' : ∀ i, Measurable fun x => η (Z' i x))
    (hΦZ' : ∀ i, Measurable fun x => Φ (η (Z' i x)))
    (hgZ' : ∀ i, Measurable fun x => g (η (Z' i x)))
    (hF : Integrable (fun x => η (Z x)) (Measure.pi μ))
    (hΦF : Integrable (fun x => Φ (η (Z x))) (Measure.pi μ))
    (ha : ∀ i x, ∀ u ∈ uIcc (Z' i x) (Z x), ∀ v ∈ uIcc (Z' i x) (Z x),
      |η v - η u| ≤ a x * |v - u|)
    (hb : ∀ i x, ∀ u ∈ uIcc (Z' i x) (Z x), ∀ v ∈ uIcc (Z' i x) (Z x),
      |g (η v) - g (η u)| ≤ b x * |v - u|) :
    ENNReal.ofReal (phiEntropy Φ (Measure.pi μ) fun x => η (Z x)) ≤
      ∑ i, ∫⁻ x, ENNReal.ofReal ((Z x - Z' i x) ^ 2 * (a x * b x) / 2) ∂Measure.pi μ := by
  refine (h.ofReal_phiEntropy_pi_le_sum_lintegral_sub_subgradient hg hηZ (fun x => hηs (hZI x)) hF
    hΦF hΦZ (u := fun i x => η (Z' i x)) (fun i x => hηs (hZI' i x)) hηZ' hΦZ' hgZ'
    fun i x y => by rw [hZi]).trans (Finset.sum_le_sum fun i _ => lintegral_mono fun x =>
      ENNReal.ofReal_le_ofReal ?_)
  have hsub : uIcc (Z' i x) (Z x) ⊆ I := hI.ordConnected.uIcc_subset (hZI' i x) (hZI x)
  have := sub_sub_subgradient_le_mul_sq (g := fun y => g y • ContinuousLinearMap.id ℝ ℝ)
    (by simpa using hg) (convex_uIcc _ _) (hηs.mono_left hsub) (ha i x) (fun u hu v hv => by
      rw [← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one]
      exact hb i x u hu v hv) left_mem_uIcc right_mem_uIcc
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs,
    sq_abs] at this
  linarith

/-- **The modified `Φ`-Sobolev inequality with an independent copy** (Boucheron, Lugosi and
Massart, first part of Theorem 14.6 and second and third part of Theorem 14.7), in a form without
monotonicity or derivatives. Let `Φ x = x * ψ x + c` with a concave nondecreasing function `ψ`, and
let `Z` be such that a change of one coordinate that decreases `Z` changes `F` and `ψ ∘ F` by at
most `a x` and `b x` times the change of `Z`. For the increasing changes replace `Z` by
`-Z`. -/
theorem ofReal_phiEntropy_pi_le_sum_lintegral_posPart_sq (h : HasJointlyConvexBregman Φ s) {c : ℝ}
    (hψ : ConcaveOn ℝ t ψ) (hψm : MonotoneOn ψ t) (hts : t ⊆ s) (ht : ∀ x ∈ t, 0 ≤ x)
    (hΦ : ∀ x ∈ t, Φ x = x * ψ x + c) (hFm : Measurable F) (hFt : ∀ x, F x ∈ t)
    (hF : Integrable F (Measure.pi μ)) (hΦF : Integrable (fun x => Φ (F x)) (Measure.pi μ))
    (hψF : Measurable fun x => ψ (F x)) {Z a b : (∀ i, X i) → ℝ} (hZ : Measurable Z)
    (ha : ∀ i x y, Z (update x i y) ≤ Z x →
      |F x - F (update x i y)| ≤ a x * (Z x - Z (update x i y)))
    (hb : ∀ i x y, Z (update x i y) ≤ Z x →
      |ψ (F x) - ψ (F (update x i y))| ≤ b x * (Z x - Z (update x i y))) :
    ENNReal.ofReal (phiEntropy Φ (Measure.pi μ) F) ≤
      ∑ i, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (max (Z x - Z (update x i y)) 0 ^ 2 * (a x * b x))
        ∂μ i ∂Measure.pi μ := by
  refine (h.ofReal_phiEntropy_pi_le_sum_lintegral_mul_sub hψ hψm hts ht hΦ hFm hFt hF hΦF
    hψF).trans (Finset.sum_le_sum fun i _ => ?_)
  have hFu := hFm.comp (measurable_update' (X := X) (a := i))
  have hψu := hψF.comp (measurable_update' (X := X) (a := i))
  have hF1 : Measurable fun q : (∀ j, X j) × X i => F q.1 := hFm.comp measurable_fst
  have hψ1 : Measurable fun q : (∀ j, X j) × X i => ψ (F q.1) := hψF.comp measurable_fst
  -- Integrate over the pairs with a smaller value of `Z` instead of `F`.
  let L (x : ∀ j, X j) (y : X i) : ℝ≥0∞ := if Z (update x i y) < Z x then
    ENNReal.ofReal ((F x - F (update x i y)) * (ψ (F x) - ψ (F (update x i y)))) else 0
  have hL : Measurable (uncurry L) := Measurable.ite
    (measurableSet_lt (hZ.comp measurable_update') (hZ.comp measurable_fst))
    ((hF1.sub hFu).mul (hψ1.sub hψu)).ennreal_ofReal measurable_const
  refine (lintegral_lintegral_update_eq_of_add_eq μ i (L := L) (K := fun x y => ENNReal.ofReal
    (max (F x - F (update x i y)) 0 * (ψ (F x) - ψ (F (update x i y)))))
    (((hF1.sub hFu).max measurable_const).mul (hψ1.sub hψu)).ennreal_ofReal hL
      fun x y => ?_).trans_le ?_
  · have hswap := ENNReal.ofReal_max_zero_mul_add (F x - F (update x i y))
      (ψ (F x) - ψ (F (update x i y)))
    simp only [neg_sub] at hswap
    simp only [L, update_idem, update_eq_self, hswap]
    rcases lt_trichotomy (Z (update x i y)) (Z x) with hlt | heq | hlt
    · simp [hlt, hlt.not_gt]
    · have := ha i x y heq.le
      simp_all
    · rw [ite_eq_right hlt.not_gt, ite_eq_left hlt, zero_add]
      congr 1
      ring
  · refine lintegral_mono fun x => lintegral_mono fun y => ?_
    simp only [L]
    split_ifs with hlt
    · refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)
      have h1 := ha i x y hlt.le
      rw [abs_mul, max_eq_left (sub_pos.2 hlt).le]
      calc _ ≤ _ := mul_le_mul h1 (hb i x y hlt.le) (abs_nonneg _) ((abs_nonneg _).trans h1)
        _ = _ := by ring
    · exact zero_le

end HasJointlyConvexBregman
