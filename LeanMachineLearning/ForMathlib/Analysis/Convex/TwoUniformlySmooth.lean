/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Analysis.Convex.Uniform.TwoUniform
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Fourier.BooleanCube.Noise.Vector
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Two-uniformly smooth spaces

A normed space is two-uniformly smooth with the constant `c` if
`(‖x + y‖² + ‖x - y‖²) / 2 ≤ ‖x‖² + c ‖y‖²`, see `TauCeti.IsTwoUniformlySmooth`. This file has two
facts about such spaces.

* The squared norm has a quadratic upper bound at every point:
  `‖x + y‖² ≤ ‖x‖² + 2 g(y) + c ‖y‖²` for a linear functional `g`. For the proof, take a functional
  that supports the ball at `x`. The bound with `2 c` in place of `c` follows directly from the
  definition. If the bound holds with a constant `C`, then the definition for `x + y / 2` and
  `y / 2` gives it with `(C + c) / 2`, so it holds with `c`.
* If `F` is two-uniformly smooth with the constant `c`, then `Lᵖ(F)` has the constant `c (p - 1)`
  for `2 ≤ p < ∞`. For real functions this is an inequality of Ball, Carlen and Lieb. The proof uses
  the two-point inequality of Bonami at every point, and Minkowski's inequality in `L^{p/2}`.

## Main results

* `TauCeti.IsTwoUniformlySmooth.exists_norm_add_sq_le`: the quadratic upper bound.
* `TauCeti.norm_add_rpow_add_norm_sub_rpow_le_of_two_le`: the two-point inequality.
* `TauCeti.IsTwoUniformlySmooth.lp`, `TauCeti.IsTwoUniformlySmooth.piLp`: the spaces `Lᵖ(F)` and
  finite `ℓ_p` products.

## References

* K. Ball, E. A. Carlen and E. H. Lieb, *Sharp uniform convexity and smoothness inequalities for
  trace norms*, Invent. Math. 115 (1994), 463–482.
* L. Dümbgen, S. van de Geer, M. Veraar and J. Wellner, *Nemirovski's inequalities revisited*,
  Amer. Math. Monthly 117 (2010), 138–160.
-/

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators

public section

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}

/-- **The quadratic upper bound in a two-uniformly smooth space.** For every `x` there is a linear
functional `g` with `‖x + y‖² ≤ ‖x‖² + 2 g(y) + c ‖y‖²` for all `y`. In an inner product space, `g`
is the inner product with `x` and `c = 1`. -/
theorem IsTwoUniformlySmooth.exists_norm_add_sq_le (h : IsTwoUniformlySmooth E c) (x : E) :
    ∃ g : StrongDual ℝ E, ∀ y, ‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * g y + c * ‖y‖ ^ 2 := by
  have h := isTwoUniformlySmooth_iff.1 h
  obtain ⟨g₀, hg₀, hgx⟩ := exists_dual_vector'' ℝ x
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hgx
  refine ⟨‖x‖ • g₀, fun y ↦ ?_⟩
  have key (n : ℕ) : ∀ y, ‖x + y‖ ^ 2 ≤
      ‖x‖ ^ 2 + 2 * (‖x‖ • g₀) y + c * (1 + (1 / 2) ^ n) * ‖y‖ ^ 2 := by
    induction n with
    | zero =>
      intro y
      have h1 := (Real.le_norm_self _).trans (g₀.le_of_opNorm_le hg₀ (x - y))
      rw [map_sub, hgx, one_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg x)
      change _ ≤ ‖x‖ ^ 2 + 2 * (‖x‖ * g₀ y) + _
      rw [pow_zero]
      linarith only [h x y, h2, sq_nonneg (‖x‖ - ‖x - y‖)]
    | succ n ih =>
      intro y
      have h1 := h (x + (2⁻¹ : ℝ) • y) ((2⁻¹ : ℝ) • y)
      have h2 := ih ((2⁻¹ : ℝ) • y)
      have h3 : x + (2⁻¹ : ℝ) • y + (2⁻¹ : ℝ) • y = x + y := by module
      have h4 : ‖(2⁻¹ : ℝ) • y‖ = ‖y‖ / 2 := by
        rw [norm_smul]
        norm_num
        ring
      rw [h3, add_sub_cancel_right, h4] at h1
      rw [h4, map_smul, smul_eq_mul] at h2
      rw [pow_succ (1 / 2 : ℝ) n]
      linarith only [h1, h2]
  refine ge_of_tendsto' (x := atTop) ?_ fun n ↦ key n y
  have hp : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using ((hp.const_add 1).const_mul c).mul_const (‖y‖ ^ 2) |>.const_add
    (‖x‖ ^ 2 + 2 * (‖x‖ • g₀) y)

/-- The mean over the cube of dimension one. -/
private lemma expect_unit_zmod_two (f : (Unit → ZMod 2) → ℝ) : 𝔼 x, f x = (f 0 + f 1) / 2 := by
  rw [Fintype.expect_equiv (Equiv.funUnique Unit (ZMod 2)) f (fun z ↦ f fun _ ↦ z) fun x ↦
    congrArg f (funext fun _ ↦ rfl), Fintype.expect_eq_sum_div_card]
  exact congrArg₂ _ (Fin.sum_univ_two fun z : Fin 2 ↦ f fun _ ↦ z) (by simp)

/-- **The two-point inequality** of Bonami for vectors: for `q ≥ 2` and `s = √(q - 1)`, the `q`-mean
of `‖a + b‖` and `‖a - b‖` is at most the quadratic mean of `‖a + s b‖` and `‖a - s b‖`. -/
theorem norm_add_rpow_add_norm_sub_rpow_le_of_two_le {q : ℝ} (hq : 2 ≤ q) (a b : E) :
    (‖a + b‖ ^ q + ‖a - b‖ ^ q) / 2 ≤
      ((‖a + √(q - 1) • b‖ ^ 2 + ‖a - √(q - 1) • b‖ ^ 2) / 2) ^ (q / 2) := by
  set s := √(q - 1)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith only [hq])
  have hs2 : s⁻¹ ^ 2 * (q - 1) ≤ 2 - 1 := by
    rw [inv_pow, Real.sq_sqrt (by linarith only [hq]), inv_mul_cancel₀ (by linarith only [hq])]
    norm_num
  let W : (Unit → ZMod 2) → ℝ := walsh {()}
  have h0 : W 0 = 1 := by simp [W]
  have h1 : W 1 = -1 := by simp [W, walsh_singleton, ZMod.val_one]
  have key := cubeNorm_norm_cubeNoise_le_of_sq_mul_le hq (by linarith only [hq]) hs2
    ((fun _ ↦ a) + fun x ↦ W x • s • b)
  have hn : cubeNoise s⁻¹ ((fun _ ↦ a) + fun x ↦ W x • s • b) = fun x ↦ a + W x • b := by
    rw [map_add, cubeNoise_const, cubeNoise_walsh_smul]
    ext x
    simp [smul_smul, hs.ne', W]
  rw [hn, cubeNorm_def, cubeNorm_def, expect_unit_zmod_two, expect_unit_zmod_two] at key
  simp only [Pi.add_apply, h0, h1, one_smul, neg_smul, ← sub_eq_add_neg, abs_norm,
    Real.rpow_two] at key
  have h := Real.rpow_le_rpow (by positivity) key (by linarith only [hq] : 0 ≤ q)
  rwa [Real.rpow_inv_rpow (by positivity) (by linarith only [hq]), ← Real.rpow_mul (by positivity),
    inv_mul_eq_div] at h

/-- **The two-point inequality in a two-uniformly smooth space**: for `q ≥ 2`,
`(‖a + b‖ ^ q + ‖a - b‖ ^ q) / 2 ≤ (‖a‖² + c (q - 1) ‖b‖²) ^ (q / 2)`. -/
theorem IsTwoUniformlySmooth.norm_add_rpow_add_norm_sub_rpow_le (h : IsTwoUniformlySmooth E c)
    {q : ℝ} (hq : 2 ≤ q) (a b : E) : (‖a + b‖ ^ q + ‖a - b‖ ^ q) / 2 ≤
      (‖a‖ ^ 2 + c * (q - 1) * ‖b‖ ^ 2) ^ (q / 2) := by
  refine (norm_add_rpow_add_norm_sub_rpow_le_of_two_le hq a b).trans
    (Real.rpow_le_rpow (by positivity) ((isTwoUniformlySmooth_iff.1 h a _).trans_eq ?_)
      (by linarith only [hq]))
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by linarith only [hq])]
  ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : Type*}
  {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}

omit [NormedSpace ℝ F] in
/-- The constant of a two-uniformly smooth space is nonnegative, unless the space is trivial. -/
theorem IsTwoUniformlySmooth.nonneg_or_subsingleton (h : IsTwoUniformlySmooth F c) :
    0 ≤ c ∨ Subsingleton F := by
  refine or_iff_not_imp_left.2 fun hc ↦ subsingleton_of_forall_eq 0 fun y ↦ ?_
  have h1 := isTwoUniformlySmooth_iff.1 h 0 y
  simp only [zero_add, zero_sub, norm_neg, norm_zero] at h1
  have h2 := mul_nonneg (neg_nonneg.2 (not_le.1 hc).le) (sq_nonneg ‖y‖)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm (by linarith only [h1, h2]) (sq_nonneg _)))

omit [NormedSpace ℝ F] in
/-- The square of the norm in `L^{p/2}`. -/
private lemma lpNorm_norm_sq {f : α → F} (hf : MemLp f p μ) :
    MemLp (fun x ↦ ‖f x‖ ^ 2) (p / 2) μ ∧ lpNorm (fun x ↦ ‖f x‖ ^ 2) (p / 2) μ =
      lpNorm f p μ ^ 2 := by
  refine ⟨by simpa using hf.norm_rpow_div (q := 2) (.inr two_ne_zero) ENNReal.ofNat_ne_top, ?_⟩
  simp only [← toReal_eLpNorm, ← Real.rpow_two]
  rw [eLpNorm_norm_rpow f hf.aestronglyMeasurable two_pos, ENNReal.ofReal_ofNat,
    ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_rpow]

omit [NormedSpace ℝ F] in
/-- The `p`-th power of the norm. -/
private lemma lpNorm_rpow_eq (hp : p ≠ 0) (hp' : p ≠ ∞) {f : α → F} (hf : MemLp f p μ) :
    lpNorm f p μ ^ p.toReal = ∫ x, ‖f x‖ ^ p.toReal ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal hp hp' hf.aestronglyMeasurable,
    Real.rpow_inv_rpow (integral_nonneg fun x ↦ by positivity) (ENNReal.toReal_pos hp hp').ne']

/-- **The inequality of Ball, Carlen and Lieb** for the `Lᵖ` norms of functions with values in a
two-uniformly smooth space, `2 ≤ p < ∞`. -/
theorem IsTwoUniformlySmooth.lpNorm_add_sq_add_lpNorm_sub_sq_le (h : IsTwoUniformlySmooth F c)
    (hp : 2 ≤ p) (hp' : p ≠ ∞) {f g : α → F} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    (lpNorm (f + g) p μ ^ 2 + lpNorm (f - g) p μ ^ 2) / 2 ≤
      lpNorm f p μ ^ 2 + c * (p.toReal - 1) * lpNorm g p μ ^ 2 := by
  obtain hc | hF := h.nonneg_or_subsingleton
  swap
  · simp [Subsingleton.elim f 0, Subsingleton.elim g 0]
  have hp0 : p ≠ 0 := (two_pos.trans_le hp).ne'
  have hr : p / 2 ≠ 0 := (ENNReal.div_pos hp0 ENNReal.ofNat_ne_top).ne'
  have hr' : p / 2 ≠ ∞ := (ENNReal.div_lt_top hp' two_ne_zero).ne
  have hr1 : 1 ≤ p / 2 := by
    rwa [ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), one_mul]
  have hrt : (p / 2).toReal = p.toReal / 2 := by simp [ENNReal.toReal_div]
  have hP : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  set K := c * (p.toReal - 1)
  have hK : 0 ≤ K := mul_nonneg hc (by linarith only [hP])
  obtain ⟨hU, hUn⟩ := lpNorm_norm_sq hf
  obtain ⟨hV, hVn⟩ := lpNorm_norm_sq hg
  have hUV := hU.add (hV.const_smul K)
  have hle : lpNorm ((fun x ↦ ‖f x‖ ^ 2) + K • fun x ↦ ‖g x‖ ^ 2) (p / 2) μ ≤
      lpNorm f p μ ^ 2 + K * lpNorm g p μ ^ 2 := by
    refine (lpNorm_add_le hU hr1).trans_eq ?_
    rw [lpNorm_const_smul, hUn, hVn, coe_nnNorm, Real.norm_of_nonneg hK]
  refine le_trans ?_ hle
  refine (Real.rpow_le_rpow_iff (z := p.toReal / 2) (by positivity) lpNorm_nonneg
    (by linarith only [hP])).1 ?_
  rw [← hrt, lpNorm_rpow_eq hr hr' hUV, hrt]
  have hsq (z : ℝ) (hz : 0 ≤ z) : (z ^ 2) ^ (p.toReal / 2) = z ^ p.toReal := by
    rw [← Real.rpow_two, ← Real.rpow_mul hz]
    congr 1
    ring
  have hmean := (convexOn_rpow (by linarith only [hP] : 1 ≤ p.toReal / 2)).2
    (Set.mem_Ici.2 (sq_nonneg (lpNorm (f + g) p μ)))
    (Set.mem_Ici.2 (sq_nonneg (lpNorm (f - g) p μ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmean
  rw [hsq _ lpNorm_nonneg, hsq _ lpNorm_nonneg, lpNorm_rpow_eq hp0 hp' (hf.add hg),
    lpNorm_rpow_eq hp0 hp' (hf.sub hg), ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hf.add hg).integrable_norm_rpow hp0 hp' |>.const_mul _)
      ((hf.sub hg).integrable_norm_rpow hp0 hp' |>.const_mul _)] at hmean
  refine le_trans (le_of_eq (by ring_nf)) (hmean.trans (integral_mono
    (((hf.add hg).integrable_norm_rpow hp0 hp' |>.const_mul _).add
      ((hf.sub hg).integrable_norm_rpow hp0 hp' |>.const_mul _))
    (by simpa only [hrt] using hUV.integrable_norm_rpow hr hr') fun x ↦ ?_))
  have hx := h.norm_add_rpow_add_norm_sub_rpow_le hP (f x) (g x)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Real.norm_of_nonneg (by positivity)]
  linarith only [hx]

/-- **`Lᵖ` spaces are two-uniformly smooth.** If `F` is two-uniformly smooth with the constant `c`,
then `Lᵖ(F)` is two-uniformly smooth with the constant `c (p - 1)`, for `2 ≤ p < ∞`. -/
theorem IsTwoUniformlySmooth.lp (h : IsTwoUniformlySmooth F c) [Fact (1 ≤ p)]
    (hp : 2 ≤ p) (hp' : p ≠ ∞) : IsTwoUniformlySmooth (Lp F p μ) (c * (p.toReal - 1)) := by
  refine isTwoUniformlySmooth_iff.2 fun f g ↦ ?_
  have hn (f : Lp F p μ) : ‖f‖ = lpNorm f p μ := by rw [Lp.norm_def, toReal_eLpNorm]
  have h1 : lpNorm (f + g : Lp F p μ) p μ = lpNorm (⇑f + ⇑g) p μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_add f g))
  have h2 : lpNorm (f - g : Lp F p μ) p μ = lpNorm (⇑f - ⇑g) p μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_sub f g))
  simp only [hn, h1, h2]
  exact h.lpNorm_add_sq_add_lpNorm_sub_sq_le hp hp' (Lp.memLp f) (Lp.memLp g)

/-- **Finite `ℓ_p` products are two-uniformly smooth.** If `F` is two-uniformly smooth with the
constant `c`, then the `ℓ_p` product of finitely many copies of `F` is two-uniformly smooth with the
constant `c (p - 1)`, for `2 ≤ p < ∞`. -/
theorem IsTwoUniformlySmooth.piLp {κ : Type*} [Fintype κ] (h : IsTwoUniformlySmooth F c)
    [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp' : p ≠ ∞) :
    IsTwoUniformlySmooth (PiLp p fun _ : κ ↦ F) (c * (p.toReal - 1)) := by
  refine isTwoUniformlySmooth_iff.2 fun x y ↦ ?_
  let _ : MeasurableSpace κ := ⊤
  have hp0 : p ≠ 0 := (two_pos.trans_le hp).ne'
  have hn (x : PiLp p fun _ : κ ↦ F) : ‖x‖ = lpNorm (⇑x) p Measure.count := by
    rw [lpNorm_eq_sum_norm_rpow_toReal hp0 hp',
      PiLp.norm_eq_sum (ENNReal.toReal_pos hp0 hp'), one_div]
    simp
  simp only [hn]
  exact h.lpNorm_add_sq_add_lpNorm_sub_sq_le hp hp' .of_discrete .of_discrete

end TauCeti
