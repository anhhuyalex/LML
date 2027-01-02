/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Set.Card
import LeanMachineLearning.ForMathlib.Combinatorics.VCDimComposition
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.MvPolynomial.Deriv
import TauCeti.RingTheory.MvPolynomial.CombinatorialNullstellensatz

/-!
# The number of sign patterns of polynomials

Let `g k`, for `k` in a set with `n` elements, be real polynomials of degree at most `r` in `p`
variables. The sets `{k | 0 ≤ g k x}`, for the points `x`, are at most `(n * r + 2) ^ p`. Without
the bound for the degrees all `2 ^ n` subsets are possible.

Here is the proof. Take one point for each of the sets. After the addition of a small constant to
the polynomials none of them is zero at these points. Let `G` be the product of the polynomials and
of `R - ∑ x i ^ 2`, for a large number `R`. For each of the chosen points, the points of the ball
with the same signs are a region where `G` has a constant sign, and `G` is zero on the boundary of
the region. This is still almost true for `G + ε * ∑ x i ^ (d + 1)` with a small `ε > 0`, for
`d = n * r + 2`. So this polynomial has a critical point in each region. The critical points are the
common zeros of polynomials `x i ^ d - f i`, where `f i` has degree less than `d`, and there are at
most `d ^ p` of them. Neither the theorem of Bézout nor the theorem of Sard is used.

The theorem of Warren has the better bound `2 * (2 * e * n * r / p) ^ p` for `n ≥ p`, for which the
set of the zeros of the polynomials has to be studied.

## Main results

* `MvPolynomial.encard_range_setOf_nonneg_eval_le`: the number of sign patterns `0 ≤ g k x`.
* `MvPolynomial.encard_range_sign_eval_le`: the number of sign vectors with the values `-1, 0, 1`.
* `MvPolynomial.encard_range_pi_le_of_forall_exists_nonneg_eval`: several stages, where the
  polynomials of a stage depend on the signs in the earlier stages.

## References

* H. E. Warren, *Lower bounds for approximation by nonlinear manifolds*, Transactions of the
  American Mathematical Society 133 (1968), 167–178.
* M. Telgarsky, *Deep learning theory lecture notes* (2021), Theorem 17.5.
-/

public section

open Filter Finset Function Set
open scoped Topology

namespace MvPolynomial

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
/-- At a local maximum of a multiple of a polynomial function its partial derivatives are zero. -/
private theorem eval_pderiv_eq_zero_of_isLocalMax {H : MvPolynomial ι ℝ} {c : ℝ} (hc : c ≠ 0)
    {x : ι → ℝ} (h : IsLocalMax (fun y ↦ c * eval y H) x) (i : ι) : eval x (pderiv i H) = 0 := by
  classical
  have hd := (hasDerivAt_eval_update H x i (x i)).const_mul c
  have hcont : ContinuousAt (fun t ↦ update x i t) (x i) := by fun_prop
  have hmax : IsLocalMax (fun t ↦ c * eval (update x i t) H) (x i) := by
    have h' : IsLocalMax (fun y ↦ c * eval y H) (update x i (x i)) := by rwa [update_eq_self]
    exact hcont.tendsto.eventually h'
  have h0 := hmax.hasDerivAt_eq_zero hd
  rw [update_eq_self] at h0
  exact (mul_eq_zero.1 h0).resolve_left hc

/-- If small perturbations of a polynomial `G` by the sum of the powers `x i ^ (d + 1)` have a
critical point in each of some disjoint regions, then there are at most `d ^ p` regions. -/
private theorem encard_le_of_eval_pderiv_eq_zero {S : Type*} {G : MvPolynomial ι ℝ} {d : ℕ}
    (hd : 0 < d) (hG : G.totalDegree ≤ d) {ε : ℝ} (hε : ε ≠ 0) {x : S → ι → ℝ}
    (hx : x.Injective)
    (h : ∀ s i, eval (x s) (pderiv i (G + C ε * ∑ j, X j ^ (d + 1))) = 0) :
    ENat.card S ≤ ((d ^ Fintype.card ι : ℕ) : ℕ∞) := by
  classical
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast hd
  have hε' : ε * (d + 1) ≠ 0 := mul_ne_zero hε (by positivity)
  have hcard := TauCeti.card_le_prod_of_eval_eq_pow
    (fun i ↦ C (-(ε * (d + 1))⁻¹) * pderiv i G) (fun _ ↦ d) (fun _ ↦ hd) x hx ?_ ?_
  · simpa using hcard
  · intro i α hα
    have h1 : (α.sum fun _ e ↦ e) ≤ d - 1 := by
      refine (le_totalDegree hα).trans ((totalDegree_mul _ _).trans ?_)
      rw [totalDegree_C, zero_add]
      exact (totalDegree_pderiv_le i G).trans (Nat.sub_le_sub_right hG 1)
    have h2 : (Finsupp.weight (fun _ : ι ↦ (d : ℝ))⁻¹ α) = (α.sum fun _ e ↦ (e : ℝ)) / d := by
      simp [Finsupp.weight_apply, Finsupp.sum, div_eq_mul_inv, Finset.sum_mul]
    rw [h2, div_lt_one hd₀]
    have h3 : (α.sum fun _ e ↦ (e : ℝ)) = ((α.sum fun _ e ↦ e : ℕ) : ℝ) := by simp [Finsupp.sum]
    rw [h3]
    exact_mod_cast (show (α.sum fun _ e ↦ e) < d by omega)
  · intro i s
    have hi := h s i
    have hp : eval (x s) (pderiv i (∑ j, X j ^ (d + 1) : MvPolynomial ι ℝ)) =
        (d + 1) * x s i ^ d := by
      simp [map_sum, pderiv_X, Pi.single_apply]
    simp only [map_add, pderiv_C_mul, map_mul, eval_C, hp] at hi
    rw [map_mul, eval_C]
    field_simp
    linarith

variable (h : κ → MvPolynomial ι ℝ)

/-- The product of the polynomials `h k` and of the polynomial `R - ∑ x i ^ 2`. -/
private noncomputable def ballProd (R : ℝ) : MvPolynomial ι ℝ :=
  (C R - ∑ i, X i ^ 2) * ∏ k, h k

omit [Fintype κ] in
variable {h} in
private theorem eval_ballProd [Fintype κ] (R : ℝ) (x : ι → ℝ) :
    eval x (ballProd h R) = (R - ∑ i, x i ^ 2) * ∏ k, eval x (h k) := by
  simp [ballProd]

variable {h} in
private theorem totalDegree_ballProd_le {r : ℕ} (hr : ∀ k, (h k).totalDegree ≤ r) (R : ℝ) :
    (ballProd h R).totalDegree ≤ Fintype.card κ * r + 2 := by
  rw [add_comm]
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_finsetSum_le fun i _ ↦ ?_)))
    exact (totalDegree_X_pow i 2).le
  · refine (totalDegree_finsetProd _ _).trans ((sum_le_sum fun k _ ↦ hr k).trans_eq ?_)
    simp

/-- The closed region of the points in a ball at which the polynomials have the same signs as at the
point `w`. -/
private def signRegion (R : ℝ) (w : ι → ℝ) : Set (ι → ℝ) :=
  {x | 0 ≤ R - ∑ i, x i ^ 2 ∧ ∀ k, 0 ≤ eval w (h k) * eval x (h k)}

variable {h}

omit [Fintype κ] in
private theorem continuous_ball (R : ℝ) : Continuous fun x : ι → ℝ ↦ R - ∑ i, x i ^ 2 :=
  continuous_const.sub (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2)

omit [Fintype κ] in
private theorem isCompact_signRegion (R : ℝ) (w : ι → ℝ) : IsCompact (signRegion h R w) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [signRegion, ofPred_and]
    refine (isClosed_le continuous_const (continuous_ball R)).inter ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun k ↦
      isClosed_le continuous_const (continuous_const.mul (continuous_eval (h k)))
  · refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := |R| + 1)).subset fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h1 : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
      single_le_sum (f := fun j ↦ x j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith [hx.1, le_abs_self R, abs_nonneg R]

/-- A point of the region at which the product is not zero is an interior point, and there the signs
are strict. -/
private theorem signRegion_mem_nhds {R : ℝ} {w x : ι → ℝ} (hx : x ∈ signRegion h R w)
    (hw : ∀ k, eval w (h k) ≠ 0) (h0 : eval x (ballProd h R) ≠ 0) :
    signRegion h R w ∈ 𝓝 x ∧ ∀ k, 0 < eval w (h k) * eval x (h k) := by
  rw [eval_ballProd] at h0
  have h1 : 0 < R - ∑ i, x i ^ 2 := lt_of_le_of_ne hx.1 (left_ne_zero_of_mul h0).symm
  have h2 (k : κ) : 0 < eval w (h k) * eval x (h k) :=
    lt_of_le_of_ne (hx.2 k) (mul_ne_zero (hw k)
      (prod_ne_zero_iff.1 (right_ne_zero_of_mul h0) k (Finset.mem_univ k))).symm
  refine ⟨?_, h2⟩
  have hc1 : ContinuousAt (fun y : ι → ℝ ↦ R - ∑ i, y i ^ 2) x := (continuous_ball R).continuousAt
  have hc2 (k : κ) : ContinuousAt (fun y ↦ eval w (h k) * eval y (h k)) x :=
    (continuous_const.mul (continuous_eval (h k))).continuousAt
  filter_upwards [hc1.eventually_const_lt h1,
    eventually_all.2 fun k ↦ (hc2 k).eventually_const_lt (h2 k)] with y hy1 hy2
  exact ⟨hy1.le, fun k ↦ (hy2 k).le⟩

/-- Small perturbations of the product have a critical point in the region of `w`. -/
private theorem exists_eval_pderiv_eq_zero {R B ε : ℝ} {w : ι → ℝ} (hwR : ∑ i, w i ^ 2 < R)
    (hw : ∀ k, eval w (h k) ≠ 0) {P : MvPolynomial ι ℝ}
    (hP : ∀ x : ι → ℝ, 0 ≤ R - ∑ i, x i ^ 2 → |eval x P| ≤ B) (hε : 0 ≤ ε)
    (hεB : 2 * (ε * B) < |eval w (ballProd h R)|) :
    ∃ x, (∀ k, 0 < eval w (h k) * eval x (h k)) ∧
      ∀ i, eval x (pderiv i (ballProd h R + C ε * P)) = 0 := by
  let c := eval w (ballProd h R)
  have hc : c ≠ 0 := by
    simp only [c, eval_ballProd]
    exact mul_ne_zero (sub_pos.2 hwR).ne' (prod_ne_zero_iff.2 fun k _ ↦ hw k)
  have hwK : w ∈ signRegion h R w := ⟨(sub_pos.2 hwR).le, fun k ↦ mul_self_nonneg _⟩
  obtain ⟨x, hxK, hmax⟩ := (isCompact_signRegion R w).exists_isMaxOn ⟨w, hwK⟩
    (f := fun y ↦ c * eval y (ballProd h R + C ε * P))
    (continuous_const.mul (continuous_eval _)).continuousOn
  have hbound (y : ι → ℝ) (hy : y ∈ signRegion h R w) : |c * (ε * eval y P)| ≤ |c| * (ε * B) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hP y hy.1) hε) (abs_nonneg c)
  have h0 : eval x (ballProd h R) ≠ 0 := by
    intro h0
    have h1 : c * eval w (ballProd h R + C ε * P) ≤ c * eval x (ballProd h R + C ε * P) :=
      hmax hwK
    simp only [map_add, map_mul, eval_C, h0, zero_add, mul_add] at h1
    have h2 := (abs_le.1 (hbound w hwK)).1
    have h3 := (abs_le.1 (hbound x hxK)).2
    have h4 : c * c = |c| * |c| := (abs_mul_abs_self c).symm
    have h5 : |c| * (2 * (ε * B)) < |c| * |c| := mul_lt_mul_of_pos_left hεB (abs_pos.2 hc)
    linarith
  obtain ⟨hnhds, hsign⟩ := signRegion_mem_nhds hxK hw h0
  exact ⟨x, hsign, eval_pderiv_eq_zero_of_isLocalMax hc (hmax.isLocalMax hnhds)⟩

/-- The number of the points at which polynomials without zeros there have different signs. -/
private theorem card_le_of_eval_ne_zero {S : Type*} [Finite S] {r : ℕ}
    (hr : ∀ k, (h k).totalDegree ≤ r) {w : S → ι → ℝ} (hw : ∀ s k, eval (w s) (h k) ≠ 0)
    (hinj : ∀ s t, (∀ k, 0 < eval (w s) (h k) * eval (w t) (h k)) → s = t) :
    ENat.card S ≤ (((Fintype.card κ * r + 2) ^ Fintype.card ι : ℕ) : ℕ∞) := by
  obtain ⟨R, hR⟩ := (finite_range fun s ↦ ∑ i, w s i ^ 2).bddAbove
  have hwR (s : S) : ∑ i, w s i ^ 2 < R + 1 := (hR (mem_range_self s)).trans_lt (lt_add_one R)
  let P : MvPolynomial ι ℝ := ∑ j, X j ^ (Fintype.card κ * r + 2 + 1)
  have hK : IsCompact {x : ι → ℝ | 0 ≤ R + 1 - ∑ i, x i ^ 2} := by
    simpa [signRegion] using isCompact_signRegion (h := fun k : Empty ↦ nomatch k) (R + 1) 0
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_eval P).continuousOn
  have hc (s : S) : 0 < |eval (w s) (ballProd h (R + 1))| := by
    rw [abs_pos, eval_ballProd]
    exact mul_ne_zero (sub_pos.2 (hwR s)).ne' (prod_ne_zero_iff.2 fun k _ ↦ hw s k)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s, 2 * (ε * B) < |eval (w s) (ballProd h (R + 1))| := by
    refine eventually_all.2 fun s ↦ ?_
    have hlim : Tendsto (fun ε : ℝ ↦ 2 * (ε * B)) (𝓝[>] 0) (𝓝 (2 * (0 * B))) :=
      ((continuous_const.mul (continuous_id.mul continuous_const)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    exact hlim.eventually_lt_const (by simpa using hc s)
  obtain ⟨ε, hε, hε₀⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have hε₀ : 0 < ε := hε₀
  choose x hx hx0 using fun s ↦ exists_eval_pderiv_eq_zero (hwR s) (hw s) hB hε₀.le (hε s)
  refine encard_le_of_eval_pderiv_eq_zero (by positivity) (totalDegree_ballProd_le hr (R + 1))
    hε₀.ne' (x := x) (fun s t hst ↦ hinj s t fun k ↦ ?_) hx0
  have h1 := hx s k
  have h2 := hx t k
  rw [← hst] at h2
  rcases lt_or_gt_of_ne (hw s k) with h3 | h3
  · have h4 := neg_of_mul_pos_right h1 h3.le
    exact mul_pos_of_neg_of_neg h3 (neg_of_mul_pos_left h2 h4.le)
  · have h4 := pos_of_mul_pos_right h1 h3.le
    exact mul_pos h3 (pos_of_mul_pos_left h2 h4.le)

/-- **The number of sign patterns of polynomials.** If `n` real polynomials in `p` variables have
degree at most `r`, then there are at most `(n * r + 2) ^ p` different sets of the form
`{k | 0 ≤ g k x}`, where `x` is a point. -/
theorem encard_range_setOf_nonneg_eval_le {g : κ → MvPolynomial ι ℝ} {r : ℕ}
    (hr : ∀ k, (g k).totalDegree ≤ r) :
    (range fun x : ι → ℝ ↦ {k | 0 ≤ eval x (g k)}).encard ≤
      (((Fintype.card κ * r + 2) ^ Fintype.card ι : ℕ) : ℕ∞) := by
  let S := range fun x : ι → ℝ ↦ {k | 0 ≤ eval x (g k)}
  choose w hw using fun s : S ↦ s.property
  have hmem (s : S) (k : κ) : k ∈ s.val ↔ 0 ≤ eval (w s) (g k) := by
    rw [← hw s]
    rfl
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s : S, ∀ k, k ∉ s.val → eval (w s) (g k) + δ < 0 := by
    refine eventually_all.2 fun s ↦ eventually_all.2 fun k ↦ ?_
    by_cases hk : k ∈ s.val
    · exact Eventually.of_forall fun δ h ↦ absurd hk h
    · have hneg : eval (w s) (g k) < 0 := not_le.1 fun h ↦ hk ((hmem s k).2 h)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (neg_pos.2 hneg))] with δ hδ _
      linarith [mem_Iio.1 hδ]
  obtain ⟨δ, hδ, hδ₀⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have hδ₀ : 0 < δ := hδ₀
  have hpos (s : S) (k : κ) (hk : k ∈ s.val) : 0 < eval (w s) (g k + C δ) := by
    rw [map_add, eval_C]
    linarith [(hmem s k).1 hk]
  have hneg (s : S) (k : κ) (hk : k ∉ s.val) : eval (w s) (g k + C δ) < 0 := by
    rw [map_add, eval_C]
    exact hδ s k hk
  refine card_le_of_eval_ne_zero (h := fun k ↦ g k + C δ) (w := w) (fun k ↦ ?_) (fun s k ↦ ?_)
    fun s t hst ↦ Subtype.ext (Set.ext fun k ↦ ?_)
  · exact (totalDegree_add _ _).trans (max_le (hr k) (by simp))
  · by_cases hk : k ∈ s.val
    · exact (hpos s k hk).ne'
    · exact (hneg s k hk).ne
  · have hk := hst k
    constructor
    · intro hs
      by_contra ht
      exact hk.not_gt (mul_neg_of_pos_of_neg (hpos s k hs) (hneg t k ht))
    · intro ht
      by_contra hs
      exact hk.not_gt (mul_neg_of_neg_of_pos (hneg s k hs) (hpos t k ht))

/-- **The number of sign vectors of polynomials.** If `n` real polynomials in `p` variables have
degree at most `r`, then there are at most `(2 * n * r + 2) ^ p` different vectors
`(sign (g k x))_k`, where `x` is a point and the signs are `-1`, `0` and `1`. -/
theorem encard_range_sign_eval_le {g : κ → MvPolynomial ι ℝ} {r : ℕ}
    (hr : ∀ k, (g k).totalDegree ≤ r) :
    (range fun (x : ι → ℝ) k ↦ SignType.sign (eval x (g k))).encard ≤
      (((2 * Fintype.card κ * r + 2) ^ Fintype.card ι : ℕ) : ℕ∞) := by
  classical
  let F (s : Set (κ ⊕ κ)) (k : κ) : SignType :=
    if Sum.inl k ∈ s then if Sum.inr k ∈ s then 0 else 1 else -1
  have hF : (fun (x : ι → ℝ) k ↦ SignType.sign (eval x (g k))) =
      F ∘ fun x ↦ {k | 0 ≤ eval x (Sum.elim g (fun k ↦ -g k) k)} := by
    ext x k
    rcases lt_trichotomy (eval x (g k)) 0 with h | h | h
    · simp [F, h, h.not_ge]
    · simp [F, h]
    · simp [F, h, h.le, h.not_ge]
  rw [hF, range_comp]
  refine (encard_image_le _ _).trans ((encard_range_setOf_nonneg_eval_le (r := r)
    (Sum.forall.2 ⟨hr, fun k ↦ (totalDegree_neg (g k)).trans_le (hr k)⟩)).trans_eq ?_)
  rw [Fintype.card_sum, two_mul]

/-- **Sign patterns in several stages.** Let `z i v` be finite sets for the parameters `v` and the
stages `i`. Suppose that for fixed results of the stages before `i`, the set `z i v` consists of the
indices at which some real polynomials in `v` are nonnegative, where the degrees are at most `d i`.
The polynomials can depend on the results of the earlier stages. Then all stages together have at
most `∏ i, (n i * d i + 2) ^ p` results, where `n i` is the number of indices of the stage `i` and
`p` is the number of parameters. -/
theorem encard_range_pi_le_of_forall_exists_nonneg_eval {m : ℕ} {κ : Fin m → Type*}
    [∀ i, Fintype (κ i)] {z : ∀ i, (ι → ℝ) → Set (κ i)} {d : Fin m → ℕ}
    (h : ∀ i v₀, ∃ g : κ i → MvPolynomial ι ℝ, (∀ k, (g k).totalDegree ≤ d i) ∧
      ∀ v, (∀ j < i, z j v = z j v₀) → z i v = {k | 0 ≤ eval v (g k)}) :
    (range fun v i ↦ z i v).encard ≤
      ((∏ i, (Fintype.card (κ i) * d i + 2) ^ Fintype.card ι : ℕ) : ℕ∞) := by
  refine encard_range_pi_le_prod id fun i v₀ ↦ ?_
  obtain ⟨g, hg, hz⟩ := h i v₀
  refine (encard_le_encard ?_).trans (encard_range_setOf_nonneg_eval_le hg)
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, (hz v hv).symm⟩

end MvPolynomial
