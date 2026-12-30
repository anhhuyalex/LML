/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IndicatorConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Product
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.Real

/-!
# When is the `Φ`-entropy convex?

For a strictly convex and twice differentiable function `Φ`, convexity of the `Φ`-entropy as a
function on bounded random variables forces `Φ'' > 0` and `1 / Φ''` concave. So this condition,
which is sufficient for the subadditivity of the `Φ`-entropy, is also necessary.

For `1 < p < 2` the function `|x| ^ p` satisfies the condition on `[0, ∞)` but not on `ℝ`, since
`1 / Φ''` is a multiple of `|x| ^ (2 - p)`. For a sum of two independent signs the subadditivity
fails: its `Φ`-entropy is `2 ^ (p - 1)`, and the sum of the two mean entropies is `2 ^ p - 2`.

## Main results

* `concaveOn_inv_of_convexOn_jensenGap`: the analytic part, for the gaps
  `l Φ(x) + (1 - l) Φ(y) - Φ(l x + (1 - l) y)`.
* `MeasureTheory.concaveOn_inv_of_convexOn_phiEntropy`: convexity of the `Φ`-entropy on functions
  with finitely many values is enough.
* `not_hasJointlyConvexBregman_abs_rpow`: `|x| ^ p` for `1 < p < 2` on the real line.
* `MeasureTheory.integral_deriv_sq_lt_phiEntropy_sq`: a counterexample to a modified `Φ`-Sobolev
  inequality with the weight at a point above `Z`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Proposition 14.3, Remark 14.6 and Theorem 14.7.
-/

public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

/-- The second derivative of a convex function of two variables in a direction, for the gap
`l Φ(x) + (1 - l) Φ(y) - Φ(l x + (1 - l) y)`. -/
private theorem jensenGap_second_order {Φ Φ' Φ'' : ℝ → ℝ} {S : Set ℝ} (hSo : IsOpen S)
    (hS : Convex ℝ S)
    (h1 : ∀ x ∈ S, HasDerivAt Φ (Φ' x) x) (h2 : ∀ x ∈ S, HasDerivAt Φ' (Φ'' x) x) {l : ℝ}
    (hl : l ∈ Ioo (0 : ℝ) 1) (hgap : ConvexOn ℝ (S ×ˢ S) fun p : ℝ × ℝ =>
      l * Φ p.1 + (1 - l) * Φ p.2 - Φ (l * p.1 + (1 - l) * p.2)) {x y : ℝ} (hx : x ∈ S)
    (hy : y ∈ S) (u v : ℝ) :
    Φ'' (l * x + (1 - l) * y) * (l * u + (1 - l) * v) ^ 2 ≤
      l * (Φ'' x * u ^ 2) + (1 - l) * (Φ'' y * v ^ 2) := by
  let c : ℝ →ᵃ[ℝ] ℝ × ℝ := AffineMap.lineMap (x, y) (x + u, y + v)
  have hc (t : ℝ) : c t = (x + t * u, y + t * v) := by
    ext <;> simp [c, AffineMap.lineMap_apply] <;> ring
  let T : Set ℝ := c ⁻¹' (S ×ˢ S)
  have hT {t : ℝ} (ht : t ∈ T) : x + t * u ∈ S ∧ y + t * v ∈ S := by
    simpa only [T, mem_preimage, hc, mem_prod] using ht
  have hTo : IsOpen T := (hSo.prod hSo).preimage c.continuous_of_finiteDimensional
  have h0 : (0 : ℝ) ∈ T := by simp [T, hc, hx, hy]
  have hl1 : 0 ≤ 1 - l := (sub_pos.2 hl.2).le
  have hin (x u t : ℝ) : HasDerivAt (fun t => x + t * u) u t := by
    simpa using ((hasDerivAt_id t).mul_const u).const_add x
  have hz {t : ℝ} (ht : t ∈ T) : l * (x + t * u) + (1 - l) * (y + t * v) ∈ S :=
    hS (hT ht).1 (hT ht).2 hl.1.le hl1 (add_sub_cancel l 1)
  have hzin (t : ℝ) : HasDerivAt (fun t => l * (x + t * u) + (1 - l) * (y + t * v))
      (l * u + (1 - l) * v) t := ((hin x u t).const_mul l).add ((hin y v t).const_mul (1 - l))
  let D (t : ℝ) : ℝ := l * (Φ' (x + t * u) * u) + (1 - l) * (Φ' (y + t * v) * v) -
    Φ' (l * (x + t * u) + (1 - l) * (y + t * v)) * (l * u + (1 - l) * v)
  have hD {t : ℝ} (ht : t ∈ T) : HasDerivAt ((fun p : ℝ × ℝ =>
      l * Φ p.1 + (1 - l) * Φ p.2 - Φ (l * p.1 + (1 - l) * p.2)) ∘ c) (D t) t := by
    simp only [Function.comp_def, hc]
    exact ((((h1 _ (hT ht).1).comp t (hin x u t)).const_mul l).add
      (((h1 _ (hT ht).2).comp t (hin y v t)).const_mul (1 - l))).sub
        ((h1 _ (hz ht)).comp t (hzin t))
  have hmono : MonotoneOn D T :=
    ((hgap.comp_affineMap c).monotoneOn_deriv fun t ht => (hD ht).differentiableAt).congr
      fun t ht => (hD ht).deriv
  have hD0 : HasDerivAt D (l * (Φ'' x * u ^ 2) + (1 - l) * (Φ'' y * v ^ 2) -
      Φ'' (l * x + (1 - l) * y) * (l * u + (1 - l) * v) ^ 2) 0 := by
    refine (((((h2 _ (hT h0).1).comp 0 (hin x u 0)).mul_const u).const_mul l).add
      ((((h2 _ (hT h0).2).comp 0 (hin y v 0)).mul_const v).const_mul (1 - l)) |>.sub
        (((h2 _ (hz h0)).comp 0 (hzin 0)).mul_const (l * u + (1 - l) * v))).congr_deriv ?_
    simp only [zero_mul, add_zero]
    ring
  exact sub_nonneg.1 (hD0.hasDerivWithinAt.nonneg_of_monotoneOn
    (accPt_principal_iff_nhdsWithin.2 (by
      rw [sdiff_eq, inter_comm, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
        (hTo.mem_nhds h0))]
      infer_instance)) hmono)

/-- The second derivative does not vanish: otherwise it would vanish on an interval. -/
private theorem ne_zero_of_jensenGap_second_order {Φ' Φ'' : ℝ → ℝ} {S : Set ℝ} (hSo : IsOpen S)
    (hS : Convex ℝ S) (h2 : ∀ x ∈ S, HasDerivAt Φ' (Φ'' x) x) (hmono : StrictMonoOn Φ' S)
    (key : ∀ {l : ℝ}, l ∈ Ioo (0 : ℝ) 1 → ∀ {x y : ℝ}, x ∈ S → y ∈ S → ∀ u v : ℝ,
      Φ'' (l * x + (1 - l) * y) * (l * u + (1 - l) * v) ^ 2 ≤
        l * (Φ'' x * u ^ 2) + (1 - l) * (Φ'' y * v ^ 2)) {x : ℝ} (hx : x ∈ S) : Φ'' x ≠ 0 := by
  intro hzero
  obtain ⟨y, hxy, hyS⟩ : ∃ y, x < y ∧ y ∈ S :=
    (Filter.nonempty_of_mem (inter_mem (self_mem_nhdsWithin (a := x) (s := Ioi x))
      (mem_nhdsWithin_of_mem_nhds (hSo.mem_nhds hx))))
  -- Then `Φ''` vanishes on `(x, y)`, so `Φ'` is constant there.
  obtain ⟨p, hxp, hpy⟩ := exists_between hxy
  obtain ⟨q, hpq, hqy⟩ := exists_between hpy
  have hsub : Icc x y ⊆ S := hS.ordConnected.out hx hyS
  have hI : Icc p q ⊆ S := (Icc_subset_Icc hxp.le hqy.le).trans hsub
  obtain ⟨r, hr, hre⟩ := exists_hasDerivAt_eq_slope Φ' Φ'' hpq
    (fun z hz => (h2 z (hI hz)).continuousAt.continuousWithinAt)
    fun z hz => h2 z (hI (Ioo_subset_Icc_self hz))
  have hr1 : x < r := hxp.trans hr.1
  have hr2 : r < y := hr.2.trans hqy
  have hyx : 0 < y - x := sub_pos.2 hxy
  have hl : (y - r) / (y - x) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.2 hr2) hyx, (div_lt_one hyx).2 (by linarith)⟩
  have hrl : (y - r) / (y - x) * x + (1 - (y - r) / (y - x)) * y = r := by
    field_simp
    ring
  have h3 := key hl hx hyS 1 0
  rw [hrl, hzero] at h3
  have h4 : 0 < Φ'' r := hre ▸ div_pos (sub_pos.2 (hmono (hI (left_mem_Icc.2 hpq.le))
    (hI (right_mem_Icc.2 hpq.le)) hpq)) (sub_pos.2 hpq)
  have h5 : 0 < Φ'' r * ((y - r) / (y - x)) ^ 2 := mul_pos h4 (pow_pos hl.1 2)
  simp only [mul_one, mul_zero, add_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h3
  exact absurd h3 (not_le.2 h5)

/-- **Necessity of the concavity of `1 / Φ''`, analytic part** (Boucheron, Lugosi and Massart, proof
of Proposition 14.3). Let `Φ` be strictly convex and twice differentiable on an open interval. If
all the gaps `l Φ(x) + (1 - l) Φ(y) - Φ(l x + (1 - l) y)` are convex functions of `(x, y)`, then
`Φ'' > 0` and `1 / Φ''` is concave. -/
theorem concaveOn_inv_of_convexOn_jensenGap {Φ Φ' Φ'' : ℝ → ℝ} {S : Set ℝ} (hSo : IsOpen S)
    (hΦ : StrictConvexOn ℝ S Φ) (h1 : ∀ x ∈ S, HasDerivAt Φ (Φ' x) x)
    (h2 : ∀ x ∈ S, HasDerivAt Φ' (Φ'' x) x) (hgap : ∀ l ∈ Ioo (0 : ℝ) 1,
      ConvexOn ℝ (S ×ˢ S) fun p : ℝ × ℝ =>
        l * Φ p.1 + (1 - l) * Φ p.2 - Φ (l * p.1 + (1 - l) * p.2)) :
    (∀ x ∈ S, 0 < Φ'' x) ∧ ConcaveOn ℝ S fun x => (Φ'' x)⁻¹ := by
  have hS := hΦ.1
  have key {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (u v : ℝ) :=
    jensenGap_second_order hSo hS h1 h2 hl (hgap l hl) hx hy u v
  have hmono : StrictMonoOn Φ' S :=
    (hΦ.strictMonoOn_deriv fun x hx => (h1 x hx).differentiableAt).congr fun x hx => (h1 x hx).deriv
  have h0 {x : ℝ} (hx : x ∈ S) : 0 ≤ Φ'' x := by
    have h := (h2 x hx).hasDerivWithinAt (s := S)
    refine h.nonneg_of_monotoneOn (accPt_principal_iff_nhdsWithin.2 ?_) hmono.monotoneOn
    rw [sdiff_eq, inter_comm,
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hSo.mem_nhds hx))]
    infer_instance
  have hpos : ∀ x ∈ S, 0 < Φ'' x := fun x hx => (h0 hx).lt_of_ne'
    (ne_zero_of_jensenGap_second_order hSo hS h2 hmono key hx)
  refine ⟨hpos, concaveOn_iff_forall_pos.2 ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩⟩
  obtain rfl : b = 1 - a := by linarith
  have h3 := key ⟨ha, by linarith⟩ hx hy (Φ'' x)⁻¹ (Φ'' y)⁻¹
  have hx0 := hpos x hx
  have hy0 := hpos y hy
  have hz0 := hpos _ (hS hx hy ha.le hb.le hab)
  simp only [smul_eq_mul] at hz0 ⊢
  have hw : 0 < a * (Φ'' x)⁻¹ + (1 - a) * (Φ'' y)⁻¹ := by positivity
  have e (z : ℝ) (hz : 0 < z) : z * z⁻¹ ^ 2 = z⁻¹ := by field_simp
  rw [e _ hx0, e _ hy0] at h3
  rw [le_inv_comm₀ hw hz0, ← one_div, le_div_iff₀ hw]
  refine le_of_mul_le_mul_right ?_ hw
  linarith

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The `Φ`-entropy of a function with two values. -/
theorem phiEntropy_piecewise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Φ : E → ℝ) {A : Set Ω} [∀ ω, Decidable (ω ∈ A)] (hA : MeasurableSet A) (x y : E) :
    phiEntropy Φ μ (A.piecewise (fun _ => x) fun _ => y) =
      μ.real A * Φ x + (1 - μ.real A) * Φ y - Φ (μ.real A • x + (1 - μ.real A) • y) := by
  simp only [phiEntropy_def, A.apply_piecewise _ _ fun _ => Φ, integral_piecewise_const hA,
    probReal_compl_eq_one_sub hA, smul_eq_mul]

/-- **Convexity of the `Φ`-entropy needs a concave `1 / Φ''`** (Boucheron, Lugosi and Massart,
Proposition 14.3). Let `μ` take every value in `(0, 1)`. If the `Φ`-entropy is convex on the
functions with finitely many values in the open interval `S`, then `Φ'' > 0` and `1 / Φ''` is
concave on `S`. -/
theorem concaveOn_inv_of_convexOn_phiEntropy {Φ Φ' Φ'' : ℝ → ℝ} {S : Set ℝ} (hSo : IsOpen S)
    (hΦ : StrictConvexOn ℝ S Φ) (h1 : ∀ x ∈ S, HasDerivAt Φ (Φ' x) x)
    (h2 : ∀ x ∈ S, HasDerivAt Φ' (Φ'' x) x)
    (hμ : ∀ θ ∈ Ioo (0 : ℝ) 1, ∃ A, MeasurableSet A ∧ μ.real A = θ)
    (h : ConvexOn ℝ {f : Ω → ℝ | Measurable f ∧ (range f).Finite ∧ ∀ ω, f ω ∈ S}
      (phiEntropy Φ μ)) : (∀ x ∈ S, 0 < Φ'' x) ∧ ConcaveOn ℝ S fun x => (Φ'' x)⁻¹ := by
  classical
  refine concaveOn_inv_of_convexOn_jensenGap hSo hΦ h1 h2 fun l hl =>
    convexOn_iff_forall_pos.2 ⟨hΦ.1.prod hΦ.1, fun p hp q hq a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  obtain ⟨A, hA, rfl⟩ := hμ a ⟨ha, by linarith⟩
  have hmem {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : A.piecewise (fun _ => x) (fun _ => y) ∈
      {f : Ω → ℝ | Measurable f ∧ (range f).Finite ∧ ∀ ω, f ω ∈ S} := by
    refine ⟨measurable_const.piecewise hA measurable_const, (Set.toFinite {x, y}).subset ?_, ?_⟩
    · rintro _ ⟨ω, rfl⟩
      by_cases hω : ω ∈ A <;> simp [hω]
    · intro ω
      by_cases hω : ω ∈ A <;> simp [hω, hx, hy]
  have key := h.2 (hmem hp.1 hq.1) (hmem hp.2 hq.2) hl.1.le (sub_pos.2 hl.2).le (add_sub_cancel l 1)
  have e : l • A.piecewise (fun _ => p.1) (fun _ => q.1) +
      (1 - l) • A.piecewise (fun _ => p.2) (fun _ => q.2) =
      A.piecewise (fun _ => l * p.1 + (1 - l) * p.2) fun _ => l * q.1 + (1 - l) * q.2 := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [e] at key
  simp only [phiEntropy_piecewise _ hA, smul_eq_mul] at key
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show l * (μ.real A * p.1 + (1 - μ.real A) * q.1) +
    (1 - l) * (μ.real A * p.2 + (1 - μ.real A) * q.2) = μ.real A * (l * p.1 + (1 - l) * p.2) +
      (1 - μ.real A) * (l * q.1 + (1 - l) * q.2) by ring]
  linarith

end MeasureTheory

section Sign

open TauCeti.Probability

/-- Integration of a function of the sum of two independent signs. -/
private theorem integral_comp_add_rademacherMeasure {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun q : ℝ × ℝ => g (q.1 + q.2)) (rademacherMeasure.prod rademacherMeasure) ∧
      ∫ q, g (q.1 + q.2) ∂rademacherMeasure.prod rademacherMeasure =
        g (-2) / 4 + g 0 / 2 + g 2 / 4 := by
  have hi (a : ℝ) (c : NNReal) : Integrable g (c • Measure.dirac a) :=
    (integrable_dirac (by finiteness)).smul_measure_nnreal
  have hm : AEMeasurable (fun q : ℝ × ℝ => q.1 + q.2) (rademacherMeasure.prod rademacherMeasure) :=
    measurable_add.aemeasurable
  have hsum := ((hi (-2) (1 / 4)).add_measure (hi 0 (1 / 2))).add_measure (hi 2 (1 / 4))
  have hconv : Integrable g (rademacherMeasure ∗ rademacherMeasure) :=
    rademacherMeasure_conv_rademacherMeasure ▸ hsum
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable hm).1 hconv,
    (integral_map hm hg.aestronglyMeasurable).symm.trans ?_⟩
  refine (congrArg (fun m => ∫ x, g x ∂m) rademacherMeasure_conv_rademacherMeasure).trans ?_
  rw [integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _)]
  simp only [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul]
  norm_num
  ring

/-- **The `Φ`-entropy for `|x| ^ p` is not subadditive on the real line if `1 < p < 2`.** For the
sum of two independent signs the `Φ`-entropy is `2 ^ (p - 1)`, and the sum of the two mean entropies
is `2 ^ p - 2`. This is a counterexample to the example `Φ x = |x| ^ p` in Remark 14.6 of Boucheron,
Lugosi and Massart: `1 / Φ''` is a multiple of `|x| ^ (2 - p)`, which is not concave on `ℝ`. -/
theorem sum_integral_phiEntropy_lt_phiEntropy_abs_rpow {p : ℝ} (h1 : 1 < p) (h2 : p < 2) :
    ∫ a, phiEntropy (fun x : ℝ => |x| ^ p) rademacherMeasure (fun b => a + b) ∂rademacherMeasure +
        ∫ b, phiEntropy (fun x : ℝ => |x| ^ p) rademacherMeasure (fun a => a + b)
          ∂rademacherMeasure <
      phiEntropy (fun x : ℝ => |x| ^ p) (rademacherMeasure.prod rademacherMeasure)
        fun q => q.1 + q.2 := by
  have hp : p ≠ 0 := (one_pos.trans h1).ne'
  have hc : Continuous fun x : ℝ => |x| ^ p :=
    continuous_abs.rpow_const fun _ => Or.inr (one_pos.trans h1).le
  have hsec (a : ℝ) (ha : a = -1 ∨ a = 1) :
      phiEntropy (fun x : ℝ => |x| ^ p) rademacherMeasure (fun b => a + b) = 2 ^ p / 2 - 1 := by
    rw [phiEntropy_def, integral_rademacherMeasure, integral_rademacherMeasure]
    rcases ha with rfl | rfl <;> norm_num [Real.zero_rpow hp] <;> ring
  have hsum : phiEntropy (fun x : ℝ => |x| ^ p) (rademacherMeasure.prod rademacherMeasure)
      (fun q => q.1 + q.2) = 2 ^ p / 2 := by
    rw [phiEntropy_def, (integral_comp_add_rademacherMeasure hc).2,
      (integral_comp_add_rademacherMeasure (g := fun x => x) continuous_id).2]
    norm_num [Real.zero_rpow hp]
    ring
  have h4 : (2 : ℝ) ^ p < 4 := by
    have := Real.rpow_lt_rpow_of_exponent_lt one_lt_two h2
    norm_num at this
    exact this
  have hsec' (b : ℝ) (hb : b = -1 ∨ b = 1) :
      phiEntropy (fun x : ℝ => |x| ^ p) rademacherMeasure (fun a => a + b) = 2 ^ p / 2 - 1 := by
    simpa only [add_comm] using hsec b hb
  simp only [hsum, integral_rademacherMeasure, hsec _ (.inl rfl), hsec _ (.inr rfl),
    hsec' _ (.inl rfl), hsec' _ (.inr rfl), smul_eq_mul]
  linarith

/-- The function `|x| ^ p` on the real line does not have a jointly convex Bregman divergence if
`1 < p < 2`, although `x ^ p` has one on `[0, ∞)`. -/
theorem _root_.not_hasJointlyConvexBregman_abs_rpow {p : ℝ} (h1 : 1 < p) (h2 : p < 2) :
    ¬ HasJointlyConvexBregman (fun x : ℝ => |x| ^ p) univ := fun h =>
  (sum_integral_phiEntropy_lt_phiEntropy_abs_rpow h1 h2).not_ge
    (h.phiEntropy_prod_le
    (integral_comp_add_rademacherMeasure continuous_id).1 (.of_forall fun _ => mem_univ _)
    (integral_comp_add_rademacherMeasure (continuous_abs.rpow_const fun _ =>
      Or.inr (one_pos.trans h1).le)).1)

/-- **The weight in the modified `Φ`-Sobolev inequality for a nonincreasing function must be taken
below `Z`.** Theorem 14.7 of Boucheron, Lugosi and Massart asks only that `Z̃ ≤ Z_i` for all `i`.
For `Φ x = x ^ 2`, `η z = z ^ 2` on `(-∞, 0]`, one variable, `Z ∈ {-2, 0}` and `Z_1 = Z̃ = 0`, the
right side `E[(Z - Z_1) ^ 2 * η'(Z̃) ^ 2 * Φ''(η(Z̃))] / 2` vanishes, and the `Φ`-entropy of `η(Z)`
is the variance `4`. -/
theorem integral_deriv_sq_lt_phiEntropy_sq :
    2⁻¹ * ∫ x, ((x - 1) - 0) ^ 2 * (deriv (fun z : ℝ => z ^ 2) 0 ^ 2 * 2) ∂rademacherMeasure <
      phiEntropy (fun x : ℝ => x ^ 2) rademacherMeasure fun x => (x - 1) ^ 2 := by
  simp only [phiEntropy_def, integral_rademacherMeasure]
  norm_num

end Sign
