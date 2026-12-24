/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module


public import LeanMachineLearning.ForMathlib.Analysis.Calculus.AdaptivePath
public import LeanMachineLearning.ForMathlib.Analysis.Convex.MonotoneFamilySupInf
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExpandingMap
public import LeanMachineLearning.ForMathlib.Order.ApproximateMinimax
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Adaptive interpolation with a small perturbation

In a model of statistical inference the free energy `φ (t, a, b)` depends on the time `t` of the
interpolation and on the signal-to-noise ratios `a` and `b` of two side channels. Along a path
with slopes `a'` and `b'` its derivative is `ℓ a' b'`, up to an error which is small if `a'` is an
overlap `q (t, a, b)` that concentrates. Overlaps concentrate only on average over the
signal-to-noise ratios, so the starting point `(a₀, b₀)` of the path is not the origin: it is
chosen in a small square, such that the sum of the errors along the path is small.

The path here is a polygon with a constant slope `b' = r` and the adaptive slope `a' = q`. Three
properties of `q` are used: it is bounded, measurable, and nondecreasing in `a` and in `b`. By the
monotonicity the map `a₀ ↦ a` is expanding along the polygon, which gives the change of variables,
and the mean slope is nondecreasing in `r`. Thus no differential equation is solved, and `q` need
not be continuous.

`AdaptivePath.lean` treats paths that start at the origin, with a bound of the error at every point.
Neither of the two sum rules implies the other: the one there needs no monotonicity of the slopes,
and the one here needs only a bound of the error on average over the starting points.

## Main definitions

* `IsAdaptiveInterpolation φ g q X R`: the hypotheses on the free energy `φ`, its directional
  derivative `g` and the adaptive slope `q`.
* `adaptiveCoordinate`: the coordinate `a` along the polygon.

## Main results

* `abs_sub_inv_mul_sum_le_add`: the sum rule for approximate derivatives. Both the version with a
  pointwise bound of the error and the version with an averaged bound start from it.
* `IsAdaptiveInterpolation.exists_start_forall_abs_sub_le`: a starting point which is good for
  all slopes `r` in a finite set.
* `IsAdaptiveInterpolation.abs_sub_iSup_iInf_le_of_forall`: the distance of a free energy from
  `sup_r inf_x (A x + B r - c * r * x)`, where `A` is convex.
* `tendsto_sub_iSup_iInf_of_isAdaptiveInterpolation`: this distance tends to zero for a family of
  models, if the overlap concentrates on average over the signal-to-noise ratios.

## References

* J. Barbier and N. Macris, *The adaptive interpolation method: a simple scheme to prove replica
  formulas in Bayesian inference*, arXiv:1705.02780.
* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, arXiv:1708.03395.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- **Sum rule for approximate derivatives.** If `D` is the mean of `d i` up to `ε`, and `d i` is
`l i` up to `e i`, then `D` is the mean of `l i` up to `ε` and the mean of the errors `e i`. -/
theorem abs_sub_inv_mul_sum_le_add {n : ℕ} {D ε : ℝ} {d l e : ℕ → ℝ}
    (h : |D - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, d i| ≤ ε) (he : ∀ i < n, |d i - l i| ≤ e i) :
    |D - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, l i| ≤ ε + (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, e i := by
  have h2 : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, d i - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, l i| ≤
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, e i := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i hi => he i (Finset.mem_range.1 hi))) (by positivity)
  exact (abs_sub_le _ _ _).trans (add_le_add h h2)

/-- The points `(t, a, b)` that paths with slopes in `[0, X] × [0, R]` can reach at the times
`t ∈ [0, 1]`, if they start in the square `[s, 2 s] ^ 2` at time `0`. -/
def adaptiveRegion (s X R : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {θ | θ.1 ∈ Icc 0 1 ∧ θ.2.1 ∈ Icc s (2 * s + θ.1 * X) ∧ θ.2.2 ∈ Icc s (2 * s + θ.1 * R)}

theorem mem_adaptiveRegion {s X R : ℝ} {θ : ℝ × ℝ × ℝ} : θ ∈ adaptiveRegion s X R ↔
    θ.1 ∈ Icc 0 1 ∧ θ.2.1 ∈ Icc s (2 * s + θ.1 * X) ∧ θ.2.2 ∈ Icc s (2 * s + θ.1 * R) :=
  .rfl

theorem convex_adaptiveRegion (s X R : ℝ) : Convex ℝ (adaptiveRegion s X R) := by
  rintro ⟨t, a, b⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ ⟨t', a', b'⟩ ⟨⟨k1, k2⟩, ⟨k3, k4⟩, k5, k6⟩
    x y hx hy hxy
  dsimp only at h1 h2 h3 h4 h5 h6 k1 k2 k3 k4 k5 k6
  obtain rfl : y = 1 - x := by linarith
  simp only [mem_adaptiveRegion, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mem_Icc]
  refine ⟨⟨by positivity, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left h2 hx, mul_le_mul_of_nonneg_left k2 hy]
  · linarith [mul_le_mul_of_nonneg_left h3 hx, mul_le_mul_of_nonneg_left k3 hy]
  · linarith [mul_le_mul_of_nonneg_left h4 hx, mul_le_mul_of_nonneg_left k4 hy]
  · linarith [mul_le_mul_of_nonneg_left h5 hx, mul_le_mul_of_nonneg_left k5 hy]
  · linarith [mul_le_mul_of_nonneg_left h6 hx, mul_le_mul_of_nonneg_left k6 hy]

theorem adaptiveRegion_subset_prod {s X R : ℝ} (hX : 0 ≤ X) (hR : 0 ≤ R) :
    adaptiveRegion s X R ⊆ Icc 0 1 ×ˢ Icc s (2 * s + X) ×ˢ Icc s (2 * s + R) :=
  fun _ h => ⟨h.1, ⟨h.2.1.1, h.2.1.2.trans (by linarith [mul_le_of_le_one_left hX h.1.2])⟩,
    h.2.2.1, h.2.2.2.trans (by linarith [mul_le_of_le_one_left hR h.1.2])⟩

theorem isCompact_adaptiveRegion {s X R : ℝ} (hX : 0 ≤ X) (hR : 0 ≤ R) :
    IsCompact (adaptiveRegion s X R) := by
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset ?_
    (adaptiveRegion_subset_prod hX hR)
  simp only [adaptiveRegion, mem_Icc]
  exact ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop)
    (by fun_prop))).inter (((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter
        ((isClosed_le (by fun_prop) (by fun_prop)).inter
          (isClosed_le (by fun_prop) (by fun_prop))))

/-- **The setting of the adaptive interpolation method.** `φ (t, a, b)` is a free energy at time
`t` with two further signal-to-noise ratios `a` and `b`, and `g θ v` is its derivative at `θ` in the
direction `v = (1, a', b')` with `a' ∈ [0, X]` and `b' ∈ [0, R]`. The adaptive slope `q` has values
in `[0, X]` and is nondecreasing in `a` and `b`. All of this is required only at the points that the
paths can reach. In a generalized linear model `a` is the variance of the known part of a Gaussian
variable, and it cannot exceed the total variance, which is `ρ * t` up to a constant. -/
structure IsAdaptiveInterpolation (φ : ℝ × ℝ × ℝ → ℝ) (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ → ℝ) (X R s : ℝ) : Prop where
  continuousOn_value : ContinuousOn φ (adaptiveRegion s X R)
  continuousOn_deriv : ContinuousOn (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => g p.1 p.2)
    (adaptiveRegion s X R ×ˢ ({1} ×ˢ Icc 0 X ×ˢ Icc 0 R))
  hasDerivAt : ∀ θ ∈ adaptiveRegion s X R, θ.1 ∈ Ioo (0 : ℝ) 1 →
    ∀ v ∈ ({1} : Set ℝ) ×ˢ Icc 0 X ×ˢ Icc 0 R, HasDerivAt (fun h : ℝ => φ (θ + h • v)) (g θ v) 0
  measurable_slope : Measurable q
  slope_mem : ∀ θ ∈ adaptiveRegion s X R, q θ ∈ Icc 0 X
  slope_mono : ∀ t a b a' b', (t, a, b) ∈ adaptiveRegion s X R →
    (t, a', b') ∈ adaptiveRegion s X R → a ≤ a' → b ≤ b' → q (t, a, b) ≤ q (t, a', b')

/-- The coordinate `a` along the polygon with step `h` that starts at `(0, a₀, b₀)` and has the
slopes `a' = q` and `b' = r`. -/
def adaptiveCoordinate (q : ℝ × ℝ × ℝ → ℝ) (h r : ℝ) (p : ℝ × ℝ) : ℕ → ℝ
  | 0 => p.1
  | i + 1 => adaptiveCoordinate q h r p i +
      h * q (h * i, adaptiveCoordinate q h r p i, p.2 + h * i * r)

section Coordinate

variable {q : ℝ × ℝ × ℝ → ℝ} {h r : ℝ} {p : ℝ × ℝ}

@[simp]
theorem adaptiveCoordinate_zero : adaptiveCoordinate q h r p 0 = p.1 := (rfl)

theorem adaptiveCoordinate_succ (i : ℕ) : adaptiveCoordinate q h r p (i + 1) =
    adaptiveCoordinate q h r p i +
      h * q (h * i, adaptiveCoordinate q h r p i, p.2 + h * i * r) := (rfl)

theorem measurable_adaptiveCoordinate (hq : Measurable q) (i : ℕ) :
    Measurable fun p => adaptiveCoordinate q h r p i := by
  induction i with
  | zero => simpa only [adaptiveCoordinate_zero] using measurable_fst
  | succ i ih =>
    simp only [adaptiveCoordinate_succ]
    fun_prop

theorem adaptiveCoordinate_eq_add_sum (i : ℕ) : adaptiveCoordinate q h r p i =
    p.1 + h * ∑ j ∈ Finset.range i,
      q (h * j, adaptiveCoordinate q h r p j, p.2 + h * j * r) := by
  induction i with
  | zero => simp
  | succ i ih => rw [adaptiveCoordinate_succ, Finset.sum_range_succ, mul_add, ← add_assoc, ← ih]

end Coordinate

namespace IsAdaptiveInterpolation

variable {φ : ℝ × ℝ × ℝ → ℝ} {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ → ℝ} {X R : ℝ}
  {n : ℕ} {r r' s : ℝ} {p p' : ℝ × ℝ}

private theorem inv_mul_mem_Icc {i : ℕ} (hi : i ≤ n) : (n : ℝ)⁻¹ * i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rw [inv_mul_eq_div]
  exact div_le_one_of_le₀ (Nat.cast_le.2 hi) n.cast_nonneg

private theorem slope_bound_nonneg (H : IsAdaptiveInterpolation φ g q X R s) (hs : 0 < s) :
    0 ≤ X := by
  have h := H.slope_mem (0, s, s) ⟨by simp, by simp [hs.le, two_mul], by simp [hs.le, two_mul]⟩
  exact h.1.trans h.2

/-- **The polygon stays in the region.** -/
theorem adaptiveCoordinate_mem_region (H : IsAdaptiveInterpolation φ g q X R s) (hs : 0 < s)
    (hr : r ∈ Icc 0 R) (hp : p ∈ Icc s (2 * s) ×ˢ Icc s (2 * s)) {i : ℕ} (hi : i ≤ n) :
    ((n : ℝ)⁻¹ * i, adaptiveCoordinate q (n : ℝ)⁻¹ r p i, p.2 + (n : ℝ)⁻¹ * i * r) ∈
      adaptiveRegion s X R := by
  have hX := H.slope_bound_nonneg hs
  have ht := inv_mul_mem_Icc hi
  suffices h : adaptiveCoordinate q (n : ℝ)⁻¹ r p i ∈ Icc p.1 (p.1 + (n : ℝ)⁻¹ * i * X) from
    ⟨ht, ⟨hp.1.1.trans h.1, h.2.trans (add_le_add_left hp.1.2 _)⟩,
      hp.2.1.trans (le_add_of_nonneg_right (mul_nonneg ht.1 hr.1)),
      add_le_add hp.2.2 (mul_le_mul_of_nonneg_left hr.2 ht.1)⟩
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' := Nat.le_of_succ_le hi
    have ht' := inv_mul_mem_Icc hi'
    obtain ⟨k1, k2⟩ := ih hi' ht'
    have hq := H.slope_mem ((n : ℝ)⁻¹ * i, adaptiveCoordinate q (n : ℝ)⁻¹ r p i,
      p.2 + (n : ℝ)⁻¹ * i * r) ⟨ht', ⟨hp.1.1.trans k1, k2.trans (add_le_add_left hp.1.2 _)⟩,
        hp.2.1.trans (le_add_of_nonneg_right (mul_nonneg ht'.1 hr.1)),
        add_le_add hp.2.2 (mul_le_mul_of_nonneg_left hr.2 ht'.1)⟩
    have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
    rw [adaptiveCoordinate_succ, Nat.cast_succ]
    exact ⟨by linarith [mul_nonneg hn hq.1], by linarith [mul_le_mul_of_nonneg_left hq.2 hn]⟩

/-- **The polygon is monotone and expanding.** A larger starting point and a larger slope `r` give
a larger coordinate, and the distance of two starting points does not decrease. -/
theorem sub_le_adaptiveCoordinate_sub (H : IsAdaptiveInterpolation φ g q X R s) (hs : 0 < s)
    (hr : r ∈ Icc 0 R) (hr' : r' ∈ Icc 0 R) (hrr : r ≤ r')
    (hp : p ∈ Icc s (2 * s) ×ˢ Icc s (2 * s)) (hp' : p' ∈ Icc s (2 * s) ×ˢ Icc s (2 * s))
    (h1 : p.1 ≤ p'.1) (h2 : p.2 ≤ p'.2) {i : ℕ} (hi : i ≤ n) : p'.1 - p.1 ≤
      adaptiveCoordinate q (n : ℝ)⁻¹ r' p' i - adaptiveCoordinate q (n : ℝ)⁻¹ r p i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' := Nat.le_of_succ_le hi
    have hq := H.slope_mono _ _ _ _ _ (H.adaptiveCoordinate_mem_region hs hr hp hi')
      (H.adaptiveCoordinate_mem_region hs hr' hp' hi') (by linarith [ih hi'])
      (add_le_add h2 (mul_le_mul_of_nonneg_left hrr (by positivity)))
    rw [adaptiveCoordinate_succ, adaptiveCoordinate_succ]
    linarith [ih hi', mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)]

/-- **Change of variables along the polygon.** The integral over the starting points of a function
at a vertex of the polygon is at most the integral of this function over the points that the
paths can reach at this time. -/
theorem setLIntegral_adaptiveCoordinate_le (H : IsAdaptiveInterpolation φ g q X R s)
    (hs : 0 < s) (hr : r ∈ Icc 0 R) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) {i : ℕ}
    (hi : i ≤ n) :
    ∫⁻ p in Icc s (2 * s) ×ˢ Icc s (2 * s),
        f (adaptiveCoordinate q (n : ℝ)⁻¹ r p i, p.2 + (n : ℝ)⁻¹ * i * r) ≤
      ∫⁻ p in Icc s (2 * s + (n : ℝ)⁻¹ * i * X) ×ˢ Icc s (2 * s + (n : ℝ)⁻¹ * i * R), f p := by
  have hm : Measurable fun p : ℝ × ℝ =>
      f (adaptiveCoordinate q (n : ℝ)⁻¹ r p i, p.2 + (n : ℝ)⁻¹ * i * r) :=
    hf.comp ((measurable_adaptiveCoordinate H.measurable_slope i).prodMk (by fun_prop))
  have hmem {a b : ℝ} (ha : a ∈ Icc s (2 * s)) (hb : b ∈ Icc s (2 * s)) :=
    H.adaptiveCoordinate_mem_region hs hr (p := (a, b)) ⟨ha, hb⟩ hi
  have hs2 : s ∈ Icc s (2 * s) := ⟨le_rfl, by linarith⟩
  rw [Measure.volume_eq_prod, setLIntegral_prod_symm _ hm.aemeasurable,
    setLIntegral_prod_symm _ hf.aemeasurable]
  calc _ ≤ ∫⁻ b in Icc s (2 * s), ∫⁻ a in Icc s (2 * s + (n : ℝ)⁻¹ * i * X),
          f (a, b + (n : ℝ)⁻¹ * i * r) := by
        refine setLIntegral_mono' measurableSet_Icc fun b hb => ?_
        exact Real.setLIntegral_comp_le_of_sub_le_sub measurableSet_Icc measurableSet_Icc
          (ρ := fun a => adaptiveCoordinate q (n : ℝ)⁻¹ r (a, b) i)
          (f := fun a => f (a, b + (n : ℝ)⁻¹ * i * r)) (fun x hx y hy hxy =>
          H.sub_le_adaptiveCoordinate_sub hs hr hr le_rfl (p := (x, b)) (p' := (y, b))
            ⟨hx, hb⟩ ⟨hy, hb⟩ hxy le_rfl hi) (fun a ha => (hmem ha hb).2.1) (by fun_prop)
    _ ≤ _ := Real.setLIntegral_comp_le_of_sub_le_sub measurableSet_Icc measurableSet_Icc
          (ρ := fun b => b + (n : ℝ)⁻¹ * i * r)
          (f := fun b => ∫⁻ a in Icc s (2 * s + (n : ℝ)⁻¹ * i * X), f (a, b))
          (fun x _ y _ _ => by simp) (fun b hb => (hmem hs2 hb).2.2) hf.lintegral_prod_left'

/-- **A common starting point for finitely many slopes.** The mean errors along the polygons with
the slopes `r ∈ G` are all at most `#G * η / s ^ 2` for one starting point in `[s, 2 s] ^ 2`, if `η`
bounds the integral of the error over the points that can be reached at every time. -/
theorem exists_start_forall_inv_mul_sum_le (H : IsAdaptiveInterpolation φ g q X R s) {η : ℝ}
    (hs : 0 < s) {e : ℝ × ℝ × ℝ → ℝ}
    (he : Measurable e) (he0 : ∀ θ, 0 ≤ e θ) (hη0 : 0 ≤ η)
    (hη : ∀ t ∈ Icc (0 : ℝ) 1,
      ∫⁻ p in Icc s (2 * s + t * X) ×ˢ Icc s (2 * s + t * R), ENNReal.ofReal (e (t, p)) ≤
        ENNReal.ofReal η)
    (hn : 0 < n) {G : Finset ℝ} (hG : ∀ r ∈ G, r ∈ Icc 0 R) :
    ∃ p ∈ Icc s (2 * s) ×ˢ Icc s (2 * s), ∀ r ∈ G, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      e ((n : ℝ)⁻¹ * i, adaptiveCoordinate q (n : ℝ)⁻¹ r p i, p.2 + (n : ℝ)⁻¹ * i * r) ≤
        G.card * η / s ^ 2 := by
  let E (p : ℝ × ℝ) (r : ℝ) (i : ℕ) : ℝ :=
    e ((n : ℝ)⁻¹ * i, adaptiveCoordinate q (n : ℝ)⁻¹ r p i, p.2 + (n : ℝ)⁻¹ * i * r)
  have hEm (r : ℝ) (i : ℕ) : Measurable fun p => ENNReal.ofReal (E p r i) :=
    (he.comp (measurable_const.prodMk ((measurable_adaptiveCoordinate H.measurable_slope i).prodMk
      (by fun_prop)))).ennreal_ofReal
  have hvol : volume (Icc s (2 * s) ×ˢ Icc s (2 * s)) = ENNReal.ofReal (s ^ 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    ring_nf
  have hs2 : 0 < s ^ 2 := by positivity
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have htot : ∫⁻ p in Icc s (2 * s) ×ˢ Icc s (2 * s),
      ∑ r ∈ G, ∑ i ∈ Finset.range n, ENNReal.ofReal (E p r i) ≤
        ENNReal.ofReal (G.card * (n * η)) := by
    rw [lintegral_finsetSum _ fun r _ => Finset.measurable_sum _ fun i _ => hEm r i,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun r hr => ?_
    rw [lintegral_finsetSum _ fun i _ => hEm r i, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ← nsmul_eq_mul]
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal η) fun i hi => ?_).trans_eq
      (by rw [Finset.card_range])
    have hi := (Finset.mem_range.1 hi).le
    exact (H.setLIntegral_adaptiveCoordinate_le hs (hG r hr)
      (f := fun p => ENNReal.ofReal (e ((n : ℝ)⁻¹ * i, p))) (by fun_prop) hi).trans
      (hη _ (inv_mul_mem_Icc hi))
  obtain ⟨p, hp, hle⟩ := exists_le_setLAverage (μ := volume) (by rw [hvol]; simpa using hs.ne')
    (by rw [hvol]; exact ENNReal.ofReal_ne_top)
    (Finset.measurable_sum G fun r _ => Finset.measurable_sum (Finset.range n)
      fun i _ => hEm r i).aemeasurable
  refine ⟨p, hp, fun r hr => ?_⟩
  rw [setLAverage_eq, hvol] at hle
  have h1 : ENNReal.ofReal (∑ i ∈ Finset.range n, E p r i) ≤
      ENNReal.ofReal (G.card * (n * η) / s ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => he0 _, ENNReal.ofReal_div_of_pos hs2]
    exact (Finset.single_le_sum (f := fun r => ∑ i ∈ Finset.range n, ENNReal.ofReal (E p r i))
      (fun _ _ => zero_le) hr).trans (hle.trans (ENNReal.div_le_div_right htot _))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  rw [inv_mul_le_iff₀ hnR]
  exact h1.trans_eq (by ring)

/-- The derivative of the free energy inside a segment of the region. -/
private theorem hasDerivAt_add_smul (H : IsAdaptiveInterpolation φ g q X R s)
    {θ v : ℝ × ℝ × ℝ} (hθ : θ ∈ adaptiveRegion s X R)
    (hv : v ∈ ({1} : Set ℝ) ×ˢ Icc 0 X ×ˢ Icc 0 R) {h : ℝ}
    (hθh : θ + h • v ∈ adaptiveRegion s X R) {w : ℝ} (hw : w ∈ Ioo 0 h) :
    HasDerivAt (fun x : ℝ => φ (θ + x • v)) (g (θ + w • v) v) w := by
  have hv1 : v.1 = 1 := hv.1
  have hh : 0 < h := hw.1.trans hw.2
  have hmem : θ + w • v ∈ adaptiveRegion s X R := by
    have h1 := (convex_adaptiveRegion s X R).add_smul_mem hθ hθh (t := w / h)
      ⟨by have := hw.1; positivity, (div_le_one hh).2 hw.2.le⟩
    rwa [smul_smul, div_mul_cancel₀ _ hh.ne'] at h1
  have ht : (θ + w • v).1 ∈ Ioo (0 : ℝ) 1 := by
    have h1 := hθ.1.1
    have h2 := hθh.1.2
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hv1, mul_one] at h2 ⊢
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have h0 := H.hasDerivAt _ hmem ht v hv
  rw [← sub_self w] at h0
  have h1 := HasDerivAt.comp (h := fun x => x - w) w h0 ((hasDerivAt_id' w).sub_const w)
  rw [mul_one] at h1
  refine h1.congr_of_eventuallyEq (.of_forall fun x => ?_)
  simp only [Function.comp_apply, add_assoc, ← add_smul, add_sub_cancel]

/-- The sum rule along polygons in the region. -/
private theorem exists_polygon_sum_rule (H : IsAdaptiveInterpolation φ g q X R s)
    (hs : 0 < s) (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ θ v : ℕ → ℝ × ℝ × ℝ, (∀ i ≤ n, θ i ∈ adaptiveRegion s X R) →
      (∀ i < n, v i ∈ ({1} : Set ℝ) ×ˢ Icc 0 X ×ˢ Icc 0 R) →
      (∀ i < n, θ (i + 1) = θ i + (n : ℝ)⁻¹ • v i) →
      |φ (θ n) - φ (θ 0) - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (θ i) (v i)| ≤ ε := by
  obtain ⟨n, hn, hpoly⟩ := exists_forall_abs_diag_polygon_sub_sum_le
    (K := adaptiveRegion s X R) (V := {1} ×ˢ Icc 0 X ×ˢ Icc 0 R)
    (Φ := fun θ _ => φ θ) (g := fun θ v _ => g θ v)
    (isCompact_adaptiveRegion (H.slope_bound_nonneg hs) hR) (convex_adaptiveRegion s X R)
    (isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)) (fun _ _ _ _ => le_rfl)
    (H.continuousOn_deriv.comp (f := fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      (p.1, p.2.1)) (by fun_prop) fun p hp => ⟨hp.1, hp.2.1⟩)
    (fun _ _ => H.continuousOn_value)
    (fun θ hθ v hv _ _ h _ hθh w hw => H.hasDerivAt_add_smul hθ hv hθh hw) hε
  exact ⟨n, hn, hpoly n le_rfl⟩

/-- **Sum rules with a common starting point.** Suppose that the derivative in the direction `(1, q
θ, r)` is `ℓ (q θ) r` up to `e θ`, and that the integral of `e` over the points that can be reached
is at most `η` at every time. Then for every finite set `G` of slopes there are a starting point in
`[s, 2 s] ^ 2` and slopes `u r i ∈ [0, X]`, nondecreasing in `r`, such that for all `r ∈ G` the
free energy at the end of the path with the mean slopes is its value at the start plus the mean of
`ℓ (u r i) r`, up to `#G * η / s ^ 2 + ε`. -/
theorem exists_start_forall_abs_sub_le (H : IsAdaptiveInterpolation φ g q X R s) {η : ℝ}
    (hs : 0 < s) {e : ℝ × ℝ × ℝ → ℝ}
    (he : Measurable e) (he0 : ∀ θ, 0 ≤ e θ) (hη0 : 0 ≤ η)
    (hη : ∀ t ∈ Icc (0 : ℝ) 1,
      ∫⁻ p in Icc s (2 * s + t * X) ×ˢ Icc s (2 * s + t * R), ENNReal.ofReal (e (t, p)) ≤
        ENNReal.ofReal η)
    {ℓ : ℝ → ℝ → ℝ} (herr : ∀ θ ∈ adaptiveRegion s X R, ∀ r ∈ Icc 0 R,
      |g θ (1, q θ, r) - ℓ (q θ) r| ≤ e θ)
    (hR : 0 ≤ R) {G : Finset ℝ} (hG : ∀ r ∈ G, r ∈ Icc 0 R) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₀ ∈ Icc s (2 * s), ∃ b₀ ∈ Icc s (2 * s), ∃ n : ℕ, 0 < n ∧ ∃ u : ℝ → ℕ → ℝ,
      (∀ r ∈ G, ∀ i < n, u r i ∈ Icc 0 X) ∧
      (∀ r ∈ G, ∀ r' ∈ G, r ≤ r' → ∀ i < n, u r i ≤ u r' i) ∧
      ∀ r ∈ G, |φ (1, a₀ + (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u r i, b₀ + r) - φ (0, a₀, b₀) -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ℓ (u r i) r| ≤ G.card * η / s ^ 2 + ε := by
  obtain ⟨n, hn, hpoly⟩ := H.exists_polygon_sum_rule hs hR hε
  obtain ⟨p, hp, hmean⟩ := H.exists_start_forall_inv_mul_sum_le hs he he0 hη0 hη hn hG
  let θ (r : ℝ) (i : ℕ) : ℝ × ℝ × ℝ :=
    ((n : ℝ)⁻¹ * i, adaptiveCoordinate q (n : ℝ)⁻¹ r p i, p.2 + (n : ℝ)⁻¹ * i * r)
  have hθ (r) (hr : r ∈ G) (i) (hi : i ≤ n) : θ r i ∈ adaptiveRegion s X R :=
    H.adaptiveCoordinate_mem_region hs (hG r hr) hp hi
  refine ⟨p.1, hp.1, p.2, hp.2, n, hn, fun r i => q (θ r i),
    fun r hr i hi => H.slope_mem _ (hθ r hr i hi.le), fun r hr r' hr' hrr i hi => ?_,
    fun r hr => ?_⟩
  · refine H.slope_mono _ _ _ _ _ (hθ r hr i hi.le) (hθ r' hr' i hi.le) ?_
      (add_le_add_right (mul_le_mul_of_nonneg_left hrr (inv_mul_mem_Icc hi.le).1) _)
    linarith [H.sub_le_adaptiveCoordinate_sub hs (hG r hr) (hG r' hr') hrr hp hp le_rfl le_rfl
      hi.le]
  · have h := hpoly (θ r) (fun i => (1, q (θ r i), r)) (hθ r hr)
      (fun i hi => ⟨rfl, H.slope_mem _ (hθ r hr i hi.le), hG r hr⟩) fun i _ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp only [θ, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Nat.cast_succ]; ring
        · simp only [θ, adaptiveCoordinate_succ, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd, smul_eq_mul]
        · simp only [θ, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Nat.cast_succ]; ring
    have h3 := abs_sub_inv_mul_sum_le_add h
      fun i hi => herr _ (hθ r hr i hi.le) r (hG r hr)
    have hend : θ r n = (1, p.1 + (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, q (θ r i), p.2 + r) := by
      simp only [θ]
      rw [adaptiveCoordinate_eq_add_sum, inv_mul_cancel₀ (Nat.cast_pos.2 hn).ne', one_mul]
    have hstart : θ r 0 = (0, p.1, p.2) := by simp [θ]
    rw [hend, hstart] at h3
    linarith [hmean r hr]

section SupInf

variable {η δ F c : ℝ} {e : ℝ × ℝ × ℝ → ℝ} {A a B : ℝ → ℝ}

/-- The sum rules for a product `c * q * r` and separated end values: with a common starting point,
`F` is `A (x r) - c * r * x r + B r` for all `r` in a finite set, with `x` nondecreasing. -/
private theorem exists_monotone_forall_abs_sub_le (H : IsAdaptiveInterpolation φ g q X R s)
    (hs : 0 < s) (hR : 0 ≤ R) (he : Measurable e)
    (he0 : ∀ θ, 0 ≤ e θ) (hη0 : 0 ≤ η) (hη : ∀ t ∈ Icc (0 : ℝ) 1,
      ∫⁻ p in Icc s (2 * s + t * X) ×ˢ Icc s (2 * s + t * R), ENNReal.ofReal (e (t, p)) ≤
        ENNReal.ofReal η)
    (herr : ∀ θ ∈ adaptiveRegion s X R, ∀ r ∈ Icc 0 R,
      |g θ (1, q θ, r) - c * r * q θ| ≤ e θ)
    (hstart : ∀ a₀ ∈ Icc s (2 * s), ∀ b₀ ∈ Icc s (2 * s), |φ (0, a₀, b₀) - F| ≤ δ)
    (hend : ∀ a₀ ∈ Icc s (2 * s), ∀ b₀ ∈ Icc s (2 * s), ∀ x ∈ Icc 0 X, ∀ r ∈ Icc 0 R,
      |φ (1, a₀ + x, b₀ + r) - (A x + B r)| ≤ δ)
    {G : Finset ℝ} (hG : ∀ r ∈ G, r ∈ Icc 0 R) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ → ℝ, (∀ r ∈ G, x r ∈ Icc 0 X) ∧ (∀ r ∈ G, ∀ r' ∈ G, r ≤ r' → x r ≤ x r') ∧
      ∀ r ∈ G, |F - (A (x r) - c * r * x r + B r)| ≤ G.card * η / s ^ 2 + ε + 2 * δ := by
  obtain ⟨a₀, ha₀, b₀, hb₀, n, hn, u, hu, humono, h⟩ := H.exists_start_forall_abs_sub_le hs
    he he0 hη0 hη (ℓ := fun x r => c * r * x) herr hR hG hε
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hx (r) (hr : r ∈ G) : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u r i ∈ Icc 0 X := by
    refine ⟨mul_nonneg (inv_pos.2 hn').le (Finset.sum_nonneg fun i hi =>
      (hu r hr i (Finset.mem_range.1 hi)).1), (inv_mul_le_iff₀ hn').2 ?_⟩
    refine (Finset.sum_le_card_nsmul _ _ X fun i hi =>
      (hu r hr i (Finset.mem_range.1 hi)).2).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul]
  refine ⟨fun r => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u r i, hx, fun r hr r' hr' hrr =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
      humono r hr r' hr' hrr i (Finset.mem_range.1 hi)) (inv_pos.2 hn').le, fun r hr => ?_⟩
  have h1 := h r hr
  rw [← Finset.mul_sum, mul_left_comm] at h1
  have h2 := abs_le.1 (hstart a₀ ha₀ b₀ hb₀)
  have h3 := abs_le.1 (hend a₀ ha₀ b₀ hb₀ _ (hx r hr) r (hG r hr))
  have h4 := abs_le.1 h1
  exact abs_le.2 ⟨by linarith [h2.1, h3.2, h4.1], by linarith [h2.2, h3.1, h4.2]⟩

/-- **The two bounds of the adaptive interpolation method.** Suppose that along the interpolation
the derivative in the direction `(1, q θ, r)` is `c * r * q θ` up to `e θ`, where the integral of
`e` over the points that can be reached is at most `η` at every time. Let the end value be `A x + B
r` and the initial value `F`, both up to `δ`. If `A` is convex with supporting slopes in `[0, c
R]`, and `B` increases by at most `β` over a distance `R / m`, then `F` differs from `sup_r inf_x
(A x + B r - c * r * x)` by at most `(m + 2) * η / s ^ 2 + 2 * δ + β`. -/
theorem abs_sub_iSup_iInf_le_of_forall (H : IsAdaptiveInterpolation φ g q X R s)
    (hs : 0 < s) (hR : 0 ≤ R) (he : Measurable e)
    (he0 : ∀ θ, 0 ≤ e θ) (hη0 : 0 ≤ η) (hη : ∀ t ∈ Icc (0 : ℝ) 1,
      ∫⁻ p in Icc s (2 * s + t * X) ×ˢ Icc s (2 * s + t * R), ENNReal.ofReal (e (t, p)) ≤
        ENNReal.ofReal η)
    (herr : ∀ θ ∈ adaptiveRegion s X R, ∀ r ∈ Icc 0 R,
      |g θ (1, q θ, r) - c * r * q θ| ≤ e θ)
    (hstart : ∀ a₀ ∈ Icc s (2 * s), ∀ b₀ ∈ Icc s (2 * s), |φ (0, a₀, b₀) - F| ≤ δ)
    (hend : ∀ a₀ ∈ Icc s (2 * s), ∀ b₀ ∈ Icc s (2 * s), ∀ x ∈ Icc 0 X, ∀ r ∈ Icc 0 R,
      |φ (1, a₀ + x, b₀ + r) - (A x + B r)| ≤ δ)
    (hc : 0 ≤ c)
    (hA : ∀ x ∈ Icc 0 X, ∀ y ∈ Icc 0 X, A x + a x * (y - x) ≤ A y)
    (ha : ∀ x ∈ Icc 0 X, a x ∈ Icc 0 (c * R)) {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 ≤ β)
    (hB : ∀ r ∈ Icc 0 R, ∀ r' ∈ Icc 0 R, r ≤ r' → r' - r ≤ R / m → B r' ≤ B r + β) :
    |F - ⨆ r : Icc 0 R, ⨅ x : Icc 0 X, (A x + B r - c * r * x)| ≤
      (m + 2) * η / s ^ 2 + 2 * δ + β := by
  have hX := H.slope_bound_nonneg hs
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hcard {G : Finset ℝ} (hG : G.card ≤ m + 2) :
      G.card * η / s ^ 2 ≤ (m + 2) * η / s ^ 2 := by
    gcongr
    exact_mod_cast hG
  refine le_of_forall_pos_le_add fun ε hε => abs_sub_iSup_iInf_le (fun r => ?_) (fun r => ?_) ?_
  · refine ⟨A 0 + B r - c * r * X, forall_mem_range.2 fun x => ?_⟩
    have h0 : (0 : ℝ) ∈ Icc 0 X := ⟨le_rfl, hX⟩
    linarith [hA 0 h0 x x.property, mul_nonneg (ha 0 h0).1 (sub_nonneg.2 x.property.1),
      mul_le_mul_of_nonneg_left x.property.2 (mul_nonneg hc r.property.1)]
  · obtain ⟨x, hx, -, h⟩ := H.exists_monotone_forall_abs_sub_le hs hR he he0 hη0 hη herr
      hstart hend (G := {(r : ℝ)}) (fun r' hr' => Finset.mem_singleton.1 hr' ▸ r.property) hε
    have h1 := (abs_le.1 (h r (Finset.mem_singleton_self _))).1
    refine ⟨⟨x r, hx r (Finset.mem_singleton_self _)⟩, ?_⟩
    linarith [hcard (G := {(r : ℝ)}) (by simp)]
  · have hgrid (k : ℕ) (hk : k ≤ m) : R / m * k ∈ Icc 0 R := by
      refine ⟨by positivity, ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ hm']
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hk) hR
    have hmem (k : ℕ) (hk : k ≤ m) :
        R / m * k ∈ (Finset.range (m + 1)).image fun k : ℕ => R / m * k :=
      Finset.mem_image_of_mem _ (Finset.mem_range_succ_iff.2 hk)
    obtain ⟨x, hx, hmono, h⟩ := H.exists_monotone_forall_abs_sub_le hs hR he he0 hη0 hη herr
      hstart hend (G := (Finset.range (m + 1)).image fun k : ℕ => R / m * k)
      (Finset.forall_mem_image.2 fun k hk => hgrid k (Finset.mem_range_succ_iff.1 hk)) hε
    have hstep (k : ℕ) : R / m * k ≤ R / m * (k + 1 : ℕ) := by gcongr; simp
    obtain ⟨k, hk, hle⟩ := exists_forall_le_add_of_monotone_family (S := Icc 0 X) (A := A) (a := a)
      (fun y hy => hy.1) hA (r := fun k => c * (R / m * k)) (x := fun k => x (R / m * k))
      (b := fun k => B (R / m * k)) hβ (fun k hk => hx _ (hmem k hk))
      (fun k hk => hmono _ (hmem k hk.le) _ (hmem _ hk) (hstep k))
      (fun k _ => mul_le_mul_of_nonneg_left (hstep k) hc)
      (fun k hk => hB _ (hgrid k hk.le) _ (hgrid _ hk) (hstep k)
        (by rw [Nat.cast_succ]; linarith))
      (by simpa using (ha _ (hx _ (hmem 0 (Nat.zero_le _)))).1)
      (by simpa only [div_mul_cancel₀ R hm'.ne'] using (ha _ (hx _ (hmem m le_rfl))).2)
      (fun k hk => h _ (hmem k hk))
    refine ⟨⟨R / m * k, hgrid k hk⟩, fun y => ?_⟩
    linarith [hle y y.property, hcard (G := (Finset.range (m + 1)).image fun k : ℕ => R / m * k)
      (Finset.card_image_le.trans (by simp))]

end SupInf

end IsAdaptiveInterpolation

/-- **The sup-inf formula from the adaptive interpolation method.** Consider a family of models
with free energies `F i`, each with an adaptive interpolation from `F i` to `A i x + B i r` for
every size `s > 0` of the square of starting points. Suppose that the derivative in the direction
`(1, q θ, r)` is `c i * r * q θ` up to an error whose integral over the points that can be reached
tends to zero uniformly in time for every `s`, that the end values are attained up to `δ` for small
starting points, that `A i` is convex with supporting slopes in `[0, c i * R]`, and that the
functions `B i` have a common Lipschitz constant. Then `F i - sup_r inf_x (A i x + B i r - c i * r
* x)` tends to zero. -/
theorem tendsto_sub_iSup_iInf_of_isAdaptiveInterpolation {ι : Type*} {l : Filter ι}
    {φ : ℝ → ι → ℝ × ℝ × ℝ → ℝ} {g : ℝ → ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ}
    {q e : ℝ → ι → ℝ × ℝ × ℝ → ℝ}
    {X R : ℝ} {F c : ι → ℝ} {A a B : ι → ℝ → ℝ} {L : NNReal} (hR : 0 ≤ R) (hc : ∀ i, 0 ≤ c i)
    (H : ∀ s > 0, ∀ i, IsAdaptiveInterpolation (φ s i) (g s i) (q s i) X R s)
    (he : ∀ s i, Measurable (e s i)) (he0 : ∀ s i θ, 0 ≤ e s i θ)
    (herr : ∀ s > 0, ∀ i, ∀ θ ∈ adaptiveRegion s X R, ∀ r ∈ Icc 0 R,
      |g s i θ (1, q s i θ, r) - c i * r * q s i θ| ≤ e s i θ)
    (hη : ∀ s > 0, ∀ η > 0, ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1,
      ∫⁻ p in Icc s (2 * s + t * X) ×ˢ Icc s (2 * s + t * R), ENNReal.ofReal (e s i (t, p)) ≤
        ENNReal.ofReal η)
    (hbd : ∀ δ > 0, ∃ s > 0, ∀ᶠ i in l, ∀ a₀ ∈ Icc s (2 * s), ∀ b₀ ∈ Icc s (2 * s),
      |φ s i (0, a₀, b₀) - F i| ≤ δ ∧ ∀ x ∈ Icc 0 X, ∀ r ∈ Icc 0 R,
        |φ s i (1, a₀ + x, b₀ + r) - (A i x + B i r)| ≤ δ)
    (hA : ∀ i, ∀ x ∈ Icc 0 X, ∀ y ∈ Icc 0 X, A i x + a i x * (y - x) ≤ A i y)
    (ha : ∀ i, ∀ x ∈ Icc 0 X, a i x ∈ Icc 0 (c i * R))
    (hB : ∀ᶠ i in l, LipschitzOnWith L (B i) (Icc 0 R)) :
    Tendsto (fun i => F i - ⨆ r : Icc 0 R, ⨅ x : Icc 0 X, (A i x + B i r - c i * r * x)) l
      (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (L * R / (ε / 4))
  have hm' : (0 : ℝ) < m := (div_nonneg (by positivity) (by positivity)).trans_lt hm
  obtain ⟨s, hs, hbd⟩ := hbd (ε / 8) (by positivity)
  have hη' : (0 : ℝ) < ε / 4 * s ^ 2 / (m + 2) := by positivity
  filter_upwards [hbd, hη s hs _ hη', hB] with i h1 h2 hB
  have h := (H s hs i).abs_sub_iSup_iInf_le_of_forall hs hR (he s i)
    (he0 s i) hη'.le h2 (herr s hs i)
    (fun a₀ ha₀ b₀ hb₀ => (h1 a₀ ha₀ b₀ hb₀).1) (fun a₀ ha₀ b₀ hb₀ => (h1 a₀ ha₀ b₀ hb₀).2) (hc i)
    (hA i) (ha i) (Nat.cast_pos.1 hm') (β := L * (R / m)) (by positivity)
    fun r hr r' hr' hrr hd => by
      have h3 := hB.dist_le_mul r' hr' r hr
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hrr)] at h3
      linarith [le_abs_self (B i r' - B i r), mul_le_mul_of_nonneg_left hd L.coe_nonneg]
  have h4 : L * (R / m) < ε / 4 := by
    rw [← mul_div_assoc, div_lt_iff₀ hm']
    exact (div_lt_iff₀' (by positivity)).1 hm
  have h5 : (m + 2 : ℝ) * (ε / 4 * s ^ 2 / (m + 2)) / s ^ 2 = ε / 4 := by field_simp
  rw [Real.dist_eq, sub_zero]
  linarith
