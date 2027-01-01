/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.JointlyConvexBregman
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Perfect

/-!
# Equivalent conditions for a jointly convex Bregman divergence on the line

Let `Φ` be twice differentiable on an open interval `S`. The following conditions are equivalent:

* the Bregman divergence `D(x, y) = Φ x - Φ y - Φ'(y) (x - y)` is convex in `(x, y)`;
* the symmetrized divergence `(Φ'(x) - Φ'(y)) (x - y)` is convex in `(x, y)`;
* `Φ''(x) v²` is convex in `(x, v)`;
* `Φ'' = 0` on `S`, or `Φ'' > 0` on `S` and `1 / Φ''` is concave;
* for every `l ∈ [0, 1]`, the gap `l Φ(x) + (1 - l) Φ(y) - Φ(l x + (1 - l) y)` in Jensen's
  inequality is convex in `(x, y)`.

If `Φ` is four times differentiable and `Φ'' > 0`, then `1 / Φ''` is concave if and only if
`2 Φ''' ² ≤ Φ'''' Φ''`. It is not assumed that `Φ` is convex, because every condition implies it.

## Main results

* `tfae_convexOn_bregmanDiv`: the equivalence of the five conditions.
* `concaveOn_inv_iff_two_mul_sq_le`: the condition on the derivatives of `Φ`.
* `concaveOn_inv_of_convexOn_jensenGap`: for a strictly convex `Φ` the gaps are convex only if
  `Φ'' > 0` and `1 / Φ''` is concave.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Proposition 14.3 and Exercise 14.2.
-/

public section

open Set Filter Topology TauCeti

variable {Φ Φ' Φ'' Φ₃ Φ₄ : ℝ → ℝ} {S : Set ℝ}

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
    (hTo.preperfect 0 h0) hmono)

/-- If the gaps in Jensen's inequality are convex, then `Φ''(x) v²` is convex in `(x, v)`. -/
theorem convexOn_mul_sq_of_convexOn_jensenGap (hSo : IsOpen S) (hS : Convex ℝ S)
    (h1 : ∀ x ∈ S, HasDerivAt Φ (Φ' x) x) (h2 : ∀ x ∈ S, HasDerivAt Φ' (Φ'' x) x)
    (hgap : ∀ l ∈ Ioo (0 : ℝ) 1, ConvexOn ℝ (S ×ˢ S) fun p : ℝ × ℝ ↦
      l * Φ p.1 + (1 - l) * Φ p.2 - Φ (l * p.1 + (1 - l) * p.2)) :
    ConvexOn ℝ (S ×ˢ univ) fun p : ℝ × ℝ ↦ Φ'' p.1 * p.2 ^ 2 := by
  refine convexOn_iff_forall_pos.2 ⟨hS.prod convex_univ, fun p hp q hq a b ha hb hab ↦ ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have hl : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, by linarith⟩
  simpa using jensenGap_second_order hSo hS h1 h2 hl (hgap a hl) hp.1 hq.1 p.2 q.2

/-- The symmetrized divergence of `x + ε v` and `x`, divided by `ε ^ 2`, tends to `Φ''(x) v ^ 2`. -/
private theorem tendsto_inv_mul_sub_mul {d x : ℝ} (h : HasDerivAt Φ' d x) (v : ℝ) :
    Tendsto (fun ε ↦ ε⁻¹ * (Φ' (x + ε * v) - Φ' x) * v) (𝓝[≠] 0) (𝓝 (d * v ^ 2)) := by
  have h3 : HasDerivAt (fun ε ↦ x + ε * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add x
  have h4 : HasDerivAt (fun ε ↦ Φ' (x + ε * v)) (d * v) 0 := h.comp_of_eq 0 h3 (by simp)
  have h5 := h4.tendsto_slope_zero.mul_const v
  simp only [zero_add, zero_mul, add_zero, smul_eq_mul] at h5
  rwa [mul_assoc, ← sq] at h5

/-- If the symmetrized divergence is convex, then `Φ''(x) v²` is convex in `(x, v)`: it is the limit
of the symmetrized divergences of `x + ε v` and `x`, divided by `ε²`. -/
theorem convexOn_mul_sq_of_convexOn_sub_mul_sub (hSo : IsOpen S) (hS : Convex ℝ S)
    (h2 : ∀ x ∈ S, HasDerivAt Φ' (Φ'' x) x)
    (h : ConvexOn ℝ (S ×ˢ S) fun p : ℝ × ℝ ↦ (Φ' p.1 - Φ' p.2) * (p.1 - p.2)) :
    ConvexOn ℝ (S ×ˢ univ) fun p : ℝ × ℝ ↦ Φ'' p.1 * p.2 ^ 2 := by
  refine ⟨hS.prod convex_univ, fun p hp q hq a b ha hb hab ↦ ?_⟩
  have hlim {p : ℝ × ℝ} (hp : p.1 ∈ S) := tendsto_inv_mul_sub_mul (h2 _ hp) p.2
  have hmem {p : ℝ × ℝ} (hp : p.1 ∈ S) : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), p.1 + ε * p.2 ∈ S :=
    nhdsWithin_le_nhds
      ((by fun_prop : Continuous fun ε ↦ p.1 + ε * p.2).continuousAt.preimage_mem_nhds
        (hSo.mem_nhds (by simpa using hp)))
  refine le_of_tendsto_of_tendsto (hlim (hS.prod convex_univ hp hq ha hb hab).1)
    (((hlim hp.1).const_mul a).add ((hlim hq.1).const_mul b)) ?_
  filter_upwards [hmem hp.1, hmem hq.1, self_mem_nhdsWithin] with ε h3 h4 (hε : ε ≠ 0)
  have hF (d z v : ℝ) : ε⁻¹ * d * v = ε⁻¹ ^ 2 * (d * (z + ε * v - z)) := by
    field_simp
    ring
  have h5 := h.2 (x := (p.1 + ε * p.2, p.1)) ⟨h3, hp.1⟩ (y := (q.1 + ε * q.2, q.1)) ⟨h4, hq.1⟩
    ha hb hab
  have e : a * (p.1 + ε * p.2) + b * (q.1 + ε * q.2) =
      a * p.1 + b * q.1 + ε * (a * p.2 + b * q.2) := by ring
  simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk, e] at h5
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [hF _ p.1, hF _ q.1, hF _ (a * p.1 + b * q.1)]
  linarith only [mul_le_mul_of_nonneg_left h5 (sq_nonneg ε⁻¹)]

/-- **If `Φ''(x) v²` is convex in `(x, v)`, then `Φ'' = 0`, or `Φ'' > 0` and `1 / Φ''` is concave.**
A zero of `Φ''` spreads to the whole open interval. -/
theorem eq_zero_or_pos_of_convexOn_mul_sq (hSo : IsOpen S)
    (h : ConvexOn ℝ (S ×ˢ univ) fun p : ℝ × ℝ ↦ Φ'' p.1 * p.2 ^ 2) :
    (∀ x ∈ S, Φ'' x = 0) ∨ (∀ x ∈ S, 0 < Φ'' x) ∧ ConcaveOn ℝ S fun x ↦ (Φ'' x)⁻¹ := by
  have key {x y a b : ℝ} (hx : x ∈ S) (hy : y ∈ S) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
      (u v : ℝ) : Φ'' (a * x + b * y) * (a * u + b * v) ^ 2 ≤
        a * (Φ'' x * u ^ 2) + b * (Φ'' y * v ^ 2) := by
    simpa using h.2 (x := (x, u)) ⟨hx, mem_univ _⟩ (y := (y, v)) ⟨hy, mem_univ _⟩ ha hb hab
  have hS : Convex ℝ S := fun x hx y hy a b ha hb hab ↦
    (h.1 (x := (x, 0)) ⟨hx, mem_univ _⟩ (y := (y, 0)) ⟨hy, mem_univ _⟩ ha hb hab).1
  have h0 {x : ℝ} (hx : x ∈ S) : 0 ≤ Φ'' x := by
    have h1 := key hx hx (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) 1 (-1)
    norm_num at h1
    linarith only [h1]
  by_cases hz : ∃ x ∈ S, Φ'' x = 0
  · -- Every point of `S` lies between `x` and another point of `S`.
    obtain ⟨x, hx, hx0⟩ := hz
    refine .inl fun y hy ↦ ?_
    have hc : Continuous fun ε : ℝ ↦ y + ε * (y - x) := by fun_prop
    have hm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), y + ε * (y - x) ∈ S :=
      nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds (hSo.mem_nhds (by simpa using hy)))
    obtain ⟨ε, hεS, hε : 0 < ε⟩ := (hm.and self_mem_nhdsWithin).exists
    have h1 := key hx hεS (a := ε / (1 + ε)) (b := 1 / (1 + ε)) (by positivity) (by positivity)
      (by field_simp; ring) 1 0
    have e : ε / (1 + ε) * x + 1 / (1 + ε) * (y + ε * (y - x)) = y := by
      field_simp
      ring
    rw [e, hx0] at h1
    have h2 : 0 < (ε / (1 + ε)) ^ 2 := by positivity
    simp only [mul_one, mul_zero, add_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h1
    exact le_antisymm (nonpos_of_mul_nonpos_left h1 h2) (h0 hy)
  push Not at hz
  have hpos : ∀ x ∈ S, 0 < Φ'' x := fun x hx ↦ (h0 hx).lt_of_ne' (hz x hx)
  refine .inr ⟨hpos, hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h3 := key hx hy ha hb hab (Φ'' x)⁻¹ (Φ'' y)⁻¹
  have hx0 := inv_pos.2 (hpos x hx)
  have hy0 := inv_pos.2 (hpos y hy)
  have hz0 := hpos _ (hS hx hy ha hb hab)
  simp only [smul_eq_mul] at hz0 ⊢
  have hw : 0 < a * (Φ'' x)⁻¹ + b * (Φ'' y)⁻¹ := by
    rcases ha.eq_or_lt with rfl | ha
    · simpa [(zero_add b).symm.trans hab] using hy0
    · positivity
  have e {z : ℝ} (hz : 0 < z) : z * z⁻¹ ^ 2 = z⁻¹ := by field_simp
  rw [e (hpos x hx), e (hpos y hy)] at h3
  rw [le_inv_comm₀ hw hz0, ← one_div, le_div_iff₀ hw]
  refine le_of_mul_le_mul_right ?_ hw
  linarith only [h3]

/-- **Necessity of the concavity of `1 / Φ''`, analytic part** (Boucheron, Lugosi and Massart, proof
of Proposition 14.3). Let `Φ` be strictly convex and twice differentiable on an open interval. If
all the gaps `l Φ(x) + (1 - l) Φ(y) - Φ(l x + (1 - l) y)` are convex functions of `(x, y)`, then
`Φ'' > 0` and `1 / Φ''` is concave. -/
theorem concaveOn_inv_of_convexOn_jensenGap (hSo : IsOpen S)
    (hΦ : StrictConvexOn ℝ S Φ) (h1 : ∀ x ∈ S, HasDerivAt Φ (Φ' x) x)
    (h2 : ∀ x ∈ S, HasDerivAt Φ' (Φ'' x) x) (hgap : ∀ l ∈ Ioo (0 : ℝ) 1,
      ConvexOn ℝ (S ×ˢ S) fun p : ℝ × ℝ =>
        l * Φ p.1 + (1 - l) * Φ p.2 - Φ (l * p.1 + (1 - l) * p.2)) :
    (∀ x ∈ S, 0 < Φ'' x) ∧ ConcaveOn ℝ S fun x => (Φ'' x)⁻¹ := by
  have h := eq_zero_or_pos_of_convexOn_mul_sq hSo
    (convexOn_mul_sq_of_convexOn_jensenGap hSo hΦ.1 h1 h2 hgap)
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨fun _ h ↦ h.elim, convex_empty, fun _ h ↦ h.elim⟩
  refine h.resolve_left fun h0 ↦ ?_
  -- Otherwise `Φ'` is constant.
  have hev : ∀ᶠ y in 𝓝[>] x, y ∈ S ∧ x < y :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hSo.mem_nhds hx)) self_mem_nhdsWithin
  obtain ⟨y, hy, hxy⟩ := hev.exists
  have hmono := hΦ.strictMonoOn_deriv (fun z hz ↦ (h1 z hz).differentiableAt) hx hy hxy
  rw [(h1 x hx).deriv, (h1 y hy).deriv] at hmono
  exact hmono.ne (hSo.is_const_of_deriv_eq_zero hΦ.1.isPreconnected
    (fun z hz ↦ (h2 z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (h2 z hz).deriv.trans (h0 z hz)) hx hy)

/-- The Bregman divergence of an affine function vanishes. -/
private theorem convexOn_bregmanDiv_of_eq_zero (hSo : IsOpen S) (hS : Convex ℝ S)
    (h1 : ∀ x ∈ S, HasDerivAt Φ (Φ' x) x) (h2 : ∀ x ∈ S, HasDerivAt Φ' (Φ'' x) x)
    (h0 : ∀ x ∈ S, Φ'' x = 0) : ConvexOn ℝ (S ×ˢ S) fun p ↦ bregmanDiv Φ p.1 p.2 := by
  have hc {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : Φ' x = Φ' y :=
    hSo.is_const_of_deriv_eq_zero hS.isPreconnected
      (fun z hz ↦ (h2 z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (h2 z hz).deriv.trans (h0 z hz)) hx hy
  refine (convexOn_const 0 (hS.prod hS)).congr fun p hp ↦ ?_
  have h3 (z) (hz : z ∈ S) : HasDerivAt (fun x ↦ Φ x - Φ' p.2 * x) 0 z :=
    ((h1 z hz).sub ((hasDerivAt_id z).const_mul (Φ' p.2))).congr_deriv (by simp [hc hz hp.2])
  have h4 := hSo.is_const_of_deriv_eq_zero hS.isPreconnected
    (fun z hz ↦ (h3 z hz).differentiableAt.differentiableWithinAt) (fun z hz ↦ (h3 z hz).deriv)
    hp.1 hp.2
  rw [(h1 _ hp.2).bregmanDiv_eq]
  linarith only [h4]

/-- **Equivalent conditions for a jointly convex Bregman divergence** (Boucheron, Lugosi and
Massart, Exercise 14.2, conditions i, ii, iii, iv and vi), for a function `Φ` which is twice
differentiable on an open interval. -/
theorem tfae_convexOn_bregmanDiv (hSo : IsOpen S) (hS : Convex ℝ S)
    (h1 : ∀ x ∈ S, HasDerivAt Φ (Φ' x) x) (h2 : ∀ x ∈ S, HasDerivAt Φ' (Φ'' x) x) :
    List.TFAE [
      ConvexOn ℝ (S ×ˢ S) fun p ↦ bregmanDiv Φ p.1 p.2,
      ConvexOn ℝ (S ×ˢ S) fun p ↦ (Φ' p.1 - Φ' p.2) * (p.1 - p.2),
      ConvexOn ℝ (S ×ˢ univ) fun p ↦ Φ'' p.1 * p.2 ^ 2,
      (∀ x ∈ S, Φ'' x = 0) ∨ (∀ x ∈ S, 0 < Φ'' x) ∧ ConcaveOn ℝ S fun x ↦ (Φ'' x)⁻¹,
      ∀ l ∈ Icc (0 : ℝ) 1, ConvexOn ℝ (S ×ˢ S) fun p ↦
        l * Φ p.1 + (1 - l) * Φ p.2 - Φ (l * p.1 + (1 - l) * p.2)] := by
  tfae_have 1 → 2 := fun h ↦ by
    have h3 := (h.comp_linearMap ((LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ))).subset
      (fun p (hp : p ∈ S ×ˢ S) ↦ ⟨hp.2, hp.1⟩) (hS.prod hS)
    refine (h.add h3).congr fun p hp ↦ ?_
    change bregmanDiv Φ p.1 p.2 + bregmanDiv Φ p.2 p.1 = _
    rw [(h1 _ hp.1).bregmanDiv_eq, (h1 _ hp.2).bregmanDiv_eq]
    ring
  tfae_have 2 → 3 := convexOn_mul_sq_of_convexOn_sub_mul_sub hSo hS h2
  tfae_have 3 → 4 := eq_zero_or_pos_of_convexOn_mul_sq hSo
  tfae_have 4 → 1 := fun h ↦ h.elim (convexOn_bregmanDiv_of_eq_zero hSo hS h1 h2)
    fun h ↦ convexOn_bregmanDiv_of_concaveOn_inv hS h1 h2 h.1 h.2
  tfae_have 1 → 5 := fun h l hl ↦ by
    have hl' : 0 ≤ 1 - l := sub_nonneg.2 hl.2
    have hm {p : ℝ × ℝ} (hp : p ∈ S ×ˢ S) : l * p.1 + (1 - l) * p.2 ∈ S :=
      hS hp.1 hp.2 hl.1 hl' (add_sub_cancel l 1)
    let z : ℝ × ℝ →ₗ[ℝ] ℝ := l • LinearMap.fst ℝ ℝ ℝ + (1 - l) • LinearMap.snd ℝ ℝ ℝ
    have h3 := (h.comp_linearMap ((LinearMap.fst ℝ ℝ ℝ).prod z)).subset
      (fun p (hp : p ∈ S ×ˢ S) ↦ ⟨hp.1, hm hp⟩) (hS.prod hS)
    have h4 := (h.comp_linearMap ((LinearMap.snd ℝ ℝ ℝ).prod z)).subset
      (fun p (hp : p ∈ S ×ˢ S) ↦ ⟨hp.2, hm hp⟩) (hS.prod hS)
    refine ((h3.smul hl.1).add (h4.smul hl')).congr fun p hp ↦ ?_
    change l * bregmanDiv Φ p.1 (l * p.1 + (1 - l) * p.2) +
      (1 - l) * bregmanDiv Φ p.2 (l * p.1 + (1 - l) * p.2) = _
    rw [(h1 _ (hm hp)).bregmanDiv_eq, (h1 _ (hm hp)).bregmanDiv_eq]
    ring
  tfae_have 5 → 3 := fun h ↦
    convexOn_mul_sq_of_convexOn_jensenGap hSo hS h1 h2
      fun l hl ↦ h l (Ioo_subset_Icc_self hl)
  tfae_finish

/-- **Concavity of `1 / Φ''` in terms of the derivatives of `Φ`** (Boucheron, Lugosi and Massart,
Exercise 14.2, condition v): for `Φ'' > 0` it means `2 Φ''' ² ≤ Φ'''' Φ''`. -/
theorem concaveOn_inv_iff_two_mul_sq_le (hSo : IsOpen S) (hS : Convex ℝ S)
    (h3 : ∀ x ∈ S, HasDerivAt Φ'' (Φ₃ x) x) (h4 : ∀ x ∈ S, HasDerivAt Φ₃ (Φ₄ x) x)
    (hpos : ∀ x ∈ S, 0 < Φ'' x) :
    (ConcaveOn ℝ S fun x ↦ (Φ'' x)⁻¹) ↔ ∀ x ∈ S, 2 * Φ₃ x ^ 2 ≤ Φ₄ x * Φ'' x := by
  have hd1 (x) (hx : x ∈ S) := (h3 x hx).fun_inv (hpos x hx).ne'
  have hd2 (x) (hx : x ∈ S) := (h4 x hx).fun_neg.fun_div ((h3 x hx).fun_pow 2)
    (pow_pos (hpos x hx) 2).ne'
  have hs (x) (hx : x ∈ S) :
      (-Φ₄ x * Φ'' x ^ 2 - -Φ₃ x * (((2 : ℕ) : ℝ) * Φ'' x ^ (2 - 1) * Φ₃ x)) /
        (Φ'' x ^ 2) ^ 2 ≤ 0 ↔ 2 * Φ₃ x ^ 2 ≤ Φ₄ x * Φ'' x := by
    have h := hpos x hx
    have e : -Φ₄ x * Φ'' x ^ 2 - -Φ₃ x * (((2 : ℕ) : ℝ) * Φ'' x ^ (2 - 1) * Φ₃ x) =
        Φ'' x * (2 * Φ₃ x ^ 2 - Φ₄ x * Φ'' x) := by
      norm_num
      ring
    have hq : 0 < (Φ'' x ^ 2) ^ 2 := by positivity
    rw [e, div_le_iff₀ hq, zero_mul, mul_nonpos_iff_pos_imp_nonpos]
    exact ⟨fun h' ↦ sub_nonpos.1 (h'.1 h), fun h' ↦ ⟨fun _ ↦ sub_nonpos.2 h', fun _ ↦ h.le⟩⟩
  rw [← forall₂_congr hs]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · refine (hd2 x hx).hasDerivWithinAt.nonpos_of_antitoneOn (s := S) ?_ ?_
    · exact hSo.preperfect x hx
    · exact (h.antitoneOn_deriv fun y hy ↦ (hd1 y hy).differentiableAt).congr
        fun y hy ↦ (hd1 y hy).deriv
  · refine concaveOn_of_hasDerivWithinAt2_nonpos hS
      (fun x hx ↦ (hd1 x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd1 x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ (hd2 x (interior_subset hx)).hasDerivWithinAt)
      fun x hx ↦ h x (interior_subset hx)
