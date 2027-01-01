/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Statistics.Learning.Rademacher.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.GeometricRiemannSum
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherComplexityOperations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.MetricProj
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Rademacher complexity and covering numbers

Let `U` be the set of the vectors of values `(f t (z i))_i` of a class on a sample of size `n`, in
the Euclidean space. The empirical Rademacher complexity of the class is bounded by the covering
numbers of `U`. The classes are arbitrary, and the centers of the covers can be any vectors.

* `TauCeti.empiricalRademacherComplexity_add_le`: subadditivity.
* `TauCeti.empiricalRademacherComplexity_le_add_of_approx`: approximation by another class.
* `TauCeti.empiricalRademacherComplexity_le_of_externalCoveringNumber`: a bound with one scale.
* `TauCeti.empiricalRademacherComplexity_le_of_chain`: chaining, for finite classes at every scale.
* `TauCeti.empiricalRademacherComplexity_le_sum_externalCoveringNumber`: the sum over dyadic scales.
* `TauCeti.empiricalRademacherComplexity_le_setIntegral_externalCoveringNumber`: Dudley's entropy
  integral, without the scales smaller than a given number.
* `TauCeti.empiricalRademacherComplexity_le_of_log_externalCoveringNumber_le`: the case of covering
  numbers whose logarithm is at most `K ^ 2 / β ^ 2`. The entropy integral diverges logarithmically.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Section 15.
-/

public section

open Filter Finset MeasureTheory Set Metric
open scoped NNReal Topology

namespace TauCeti

variable {S T Z : Type*} {n : ℕ} {f g : T → Z → ℝ} {z : Fin n → Z}

/-- The empirical Rademacher complexity is subadditive. -/
theorem empiricalRademacherComplexity_add_le (f g : T → Z → ℝ) (z : Fin n → Z) :
    empiricalRademacherComplexity (fun t w ↦ f t w + g t w) z ≤
      empiricalRademacherComplexity f z + empiricalRademacherComplexity g z := by
  simp only [empiricalRademacherComplexity_def]
  rw [← EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 (by positivity))
    (EReal.coe_ne_top _), ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ iSup_le fun t ↦ ?_)
    (EReal.coe_nonneg.2 (by positivity))
  simp only [mul_add, Finset.sum_add_distrib, EReal.coe_add]
  exact add_le_add
    (le_iSup (fun t ↦ (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal)) t)
    (le_iSup (fun t ↦ (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * g t (z i) : ℝ) : EReal)) t)

/-- If the vectors of values of a class on the sample have Euclidean norm at most `a`, then the
empirical Rademacher complexity is at most `a * √n / n`. -/
theorem empiricalRademacherComplexity_le_of_sqrt_sum_sq_le {a : ℝ}
    (h : ∀ t, √(∑ i, f t (z i) ^ 2) ≤ a) :
    empiricalRademacherComplexity f z ≤ ((a * √n / n : ℝ) : EReal) := by
  refine empiricalRademacherComplexity_le_of_forall_selection fun τ ↦
    Finset.expect_le Finset.univ_nonempty fun σ _ ↦ ?_
  have h₁ := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ labelSign (σ i))
    fun i ↦ f (τ σ) (z i)
  have h₂ : ∑ i, labelSign (σ i) ^ 2 = n := by
    simp [← sq_abs (labelSign _), abs_labelSign]
  rw [h₂, mul_comm] at h₁
  exact h₁.trans (by gcongr; exact h _)

/-- **Approximation by another class**: if every vector of values of the class `f` has Euclidean
distance at most `a` from a vector of values of the class `g`, then the empirical Rademacher
complexities differ by at most `a * √n / n`. -/
theorem empiricalRademacherComplexity_le_add_of_approx {g : S → Z → ℝ} {a : ℝ}
    (h : ∀ t, ∃ s, √(∑ i, (f t (z i) - g s (z i)) ^ 2) ≤ a) :
    empiricalRademacherComplexity f z ≤
      empiricalRademacherComplexity g z + ((a * √n / n : ℝ) : EReal) := by
  choose π hπ using h
  have hf : f = fun t w ↦ g (π t) w + (f t w - g (π t) w) := by
    ext t w
    ring
  calc empiricalRademacherComplexity f z
      ≤ empiricalRademacherComplexity (fun t ↦ g (π t)) z +
          empiricalRademacherComplexity (fun t w ↦ f t w - g (π t) w) z := by
        conv_lhs => rw [hf]
        exact empiricalRademacherComplexity_add_le _ _ z
    _ ≤ _ := add_le_add (empiricalRademacherComplexity_comp_left_le g π z)
        (empiricalRademacherComplexity_le_of_sqrt_sum_sq_le hπ)

/-- **Chaining.** For `i ≤ N` let `g i` be finite classes, where `g 0` has at most one member, and
let `π i t` be the member of `g i` which approximates `f t`, with Euclidean distance at most `a i`
on the sample. Then the empirical Rademacher complexity of `f` is bounded by the last distance and
by the sum of the complexities of the increments. -/
theorem empiricalRademacherComplexity_le_of_chain {S : ℕ → Type*} [∀ i, Fintype (S i)]
    [Subsingleton (S 0)] {g : ∀ i, S i → Z → ℝ} {a : ℕ → ℝ} (π : ∀ i, T → S i)
    (h : ∀ i t, √(∑ k, (f t (z k) - g i (π i t) (z k)) ^ 2) ≤ a i) (N : ℕ) :
    empiricalRademacherComplexity f z ≤ (((a N * √n + ∑ i ∈ Finset.range N,
      (a (i + 1) + a i) * √(2 * Real.log (Fintype.card (S (i + 1)) * Fintype.card (S i)))) / n :
        ℝ) : EReal) := by
  classical
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  have hchain (N : ℕ) : empiricalRademacherComplexity (fun t ↦ g N (π N t)) z ≤
      (((∑ i ∈ Finset.range N, (a (i + 1) + a i) *
        √(2 * Real.log (Fintype.card (S (i + 1)) * Fintype.card (S i)))) / n : ℝ) : EReal) := by
    induction N with
    | zero =>
      let _ : Unique (S 0) := uniqueOfSubsingleton (π 0 hT.some)
      simpa using empiricalRademacherComplexity_comp_left_le (g 0) (π 0) z
    | succ N ih =>
      let I := {p : S (N + 1) × S N // ∃ t, π (N + 1) t = p.1 ∧ π N t = p.2}
      have hcard : (Fintype.card I : ℝ) ≤ Fintype.card (S (N + 1)) * Fintype.card (S N) := by
        exact_mod_cast (Fintype.card_subtype_le _).trans_eq (Fintype.card_prod _ _)
      have hpos : (0 : ℝ) < Fintype.card I := by
        have : Nonempty I := ⟨⟨(_, _), hT.some, rfl, rfl⟩⟩
        exact_mod_cast Fintype.card_pos
      have hinc := empiricalRademacherComplexity_le_massart
        (fun (p : I) w ↦ g (N + 1) p.val.1 w - g N p.val.2 w) z (a (N + 1) + a N) (by
          rintro ⟨_, t, hp, hq⟩
          simp only [← hp, ← hq]
          have h₁ := norm_sub_le_norm_sub_add_norm_sub
            (WithLp.toLp 2 fun k ↦ g (N + 1) (π (N + 1) t) (z k))
            (WithLp.toLp 2 fun k ↦ f t (z k)) (WithLp.toLp 2 fun k ↦ g N (π N t) (z k))
          simp only [EuclideanSpace.norm_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at h₁
          refine h₁.trans (add_le_add ?_ (h N t))
          simpa only [sub_sq_comm] using h (N + 1) t)
      have hsplit : (fun t ↦ g (N + 1) (π (N + 1) t)) = fun t w ↦ g N (π N t) w +
          (g (N + 1) (π (N + 1) t) w - g N (π N t) w) := by
        ext t w
        ring
      rw [hsplit, Finset.sum_range_succ, add_div, EReal.coe_add]
      refine (empiricalRademacherComplexity_add_le _ _ z).trans (add_le_add ih ?_)
      refine (empiricalRademacherComplexity_comp_left_le
        (fun (p : I) w ↦ g (N + 1) p.val.1 w - g N p.val.2 w)
        (fun t ↦ ⟨(π (N + 1) t, π N t), t, rfl, rfl⟩) z).trans (hinc.trans ?_)
      have ha (i : ℕ) : 0 ≤ a i := (Real.sqrt_nonneg _).trans (h i hT.some)
      rw [EReal.coe_le_coe_iff]
      have := ha N
      have := ha (N + 1)
      gcongr
  rw [add_comm, add_div, EReal.coe_add]
  refine (empiricalRademacherComplexity_le_add_of_approx
    (g := fun t ↦ g N (π N t)) fun t ↦ ⟨t, h N t⟩).trans (add_le_add_left (hchain N) _)

/-- The set of the vectors of values of the class on the sample, in the Euclidean space. -/
local notation "values(" f ", " z ")" =>
  range fun t ↦ (WithLp.toLp 2 fun i ↦ f t (z i) : EuclideanSpace ℝ _)

/-- A finite cover of the set of the vectors of values, with the smallest number of centers. -/
private theorem exists_cover {ε : ℝ≥0} (h : externalCoveringNumber ε values(f, z) ≠ ⊤) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin n)),
      C.card ≤ (externalCoveringNumber ε values(f, z)).toNat ∧
        ∀ t, ∃ v ∈ C, dist (WithLp.toLp 2 fun i ↦ f t (z i)) v ≤ ε := by
  obtain ⟨C, hcard, hC⟩ := externalCoveringNumber_le_natCast_iff.1 (ENat.natCast_toNat h).ge
  refine ⟨C, hcard, fun t ↦ ?_⟩
  obtain ⟨v, hv, hdist⟩ := hC (mem_range_self t)
  exact ⟨v, hv, edist_le_coe.1 hdist⟩

/-- The Euclidean distance of a vector of values from a vector, as the root of a sum. -/
private lemma sqrt_sum_sq_eq_dist (t : T) (v : EuclideanSpace ℝ (Fin n)) :
    √(∑ i, (f t (z i) - v i) ^ 2) = dist (WithLp.toLp 2 fun i ↦ f t (z i)) v := by
  simp [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]

/-- If one covering number of the set of vectors of values is finite, then all covering numbers at
positive scales are. -/
private theorem externalCoveringNumber_ne_top_of_ne_top {R ε : ℝ≥0}
    (h : externalCoveringNumber R values(f, z) ≠ ⊤) (hε : ε ≠ 0) :
    externalCoveringNumber ε values(f, z) ≠ ⊤ := by
  obtain ⟨C, -, hC⟩ := exists_cover h
  have hb : Bornology.IsBounded values(f, z) := by
    refine ((Bornology.isBounded_biUnion_finset C).2 fun v _ ↦
      isBounded_closedBall (x := v) (r := R)).subset (range_subset_iff.2 fun t ↦ ?_)
    obtain ⟨v, hv, hdist⟩ := hC t
    exact mem_biUnion hv hdist
  exact (hb.isCompact_closure.totallyBounded.subset subset_closure).externalCoveringNumber_ne_top hε

/-- **One scale.** If the vectors of values have Euclidean norm at most `R`, then for every `ε > 0`
the empirical Rademacher complexity is at most `(ε √n + R √(2 log N(ε))) / n`, where `N(ε)` is the
external covering number of the set of the vectors of values: the centers can be any vectors. -/
theorem empiricalRademacherComplexity_le_of_externalCoveringNumber {R : ℝ} {ε : ℝ≥0} (hε : ε ≠ 0)
    (hR : ∀ t, √(∑ i, f t (z i) ^ 2) ≤ R) :
    empiricalRademacherComplexity f z ≤ (((ε * √n +
      R * √(2 * Real.log (externalCoveringNumber ε values(f, z)).toNat)) / n : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  have hR₀ : 0 ≤ R := (Real.sqrt_nonneg _).trans (hR hT.some)
  have hmem (t : T) : WithLp.toLp 2 (fun i ↦ f t (z i)) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    simpa [EuclideanSpace.norm_eq] using hR t
  have hball : IsComplete (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isClosed_closedBall.isComplete
  have hfin : externalCoveringNumber ε values(f, z) ≠ ⊤ :=
    ((isCompact_closedBall _ _).totallyBounded.subset
      (range_subset_iff.2 hmem)).externalCoveringNumber_ne_top hε
  obtain ⟨C, hcard, hC⟩ := exists_cover hfin
  -- the centers are replaced by their projections to the ball
  let g (v : C) (i : Fin n) : ℝ := metricProj (closedBall 0 R) (v : EuclideanSpace ℝ (Fin n)) i
  have happrox (t : T) : ∃ v : C, √(∑ i, (f t (z i) - g v i) ^ 2) ≤ ε := by
    obtain ⟨v, hv, hdist⟩ := hC t
    refine ⟨⟨v, hv⟩, ?_⟩
    rw [sqrt_sum_sq_eq_dist, dist_comm, dist_eq_norm]
    refine (norm_metricProj_sub_le hball (convex_closedBall 0 R) v (hmem t)).trans ?_
    rwa [← dist_eq_norm, dist_comm]
  have hg (v : C) : √(∑ i, g v i ^ 2) ≤ R := by
    have h := metricProj_mem ⟨0, mem_closedBall_self hR₀⟩ hball (convex_closedBall 0 R) v
    simpa [EuclideanSpace.norm_eq] using h
  have hC₀ : 0 < C.card := Finset.card_pos.2 ((hC hT.some).imp fun v hv ↦ hv.1)
  calc empiricalRademacherComplexity f z
      = empiricalRademacherComplexity (fun t i ↦ f t (z i)) id :=
        (empiricalRademacherComplexity_comp_right f z id).symm
    _ ≤ empiricalRademacherComplexity g id + ((ε * √n / n : ℝ) : EReal) :=
        empiricalRademacherComplexity_le_add_of_approx happrox
    _ ≤ ((R * √(2 * Real.log (Fintype.card C)) / n : ℝ) : EReal) + ((ε * √n / n : ℝ) : EReal) :=
        add_le_add_left (empiricalRademacherComplexity_le_massart g id R hg) _
    _ ≤ _ := by
        rw [← EReal.coe_add, ← add_div, add_comm, Fintype.card_coe]
        exact EReal.coe_le_coe_iff.2 (by gcongr)

/-- **Dyadic scales.** Let the set `U` of the vectors of values be in a ball of radius `R`. In other
words, its external covering number at the scale `R` is at most `1`. Then for every `N`
the empirical Rademacher complexity is at most
`(R 2⁻ᴺ √n + 6 R ∑ 2⁻ⁱ √(log N(R 2⁻ⁱ))) / n` with the sum over `1 ≤ i ≤ N`. -/
theorem empiricalRademacherComplexity_le_sum_externalCoveringNumber {R : ℝ≥0} (hR : R ≠ 0)
    (h1 : externalCoveringNumber R values(f, z) ≤ 1) (N : ℕ) :
    empiricalRademacherComplexity f z ≤ (((R * 2⁻¹ ^ N * √n + 6 * ∑ i ∈ Finset.range N,
      R * 2⁻¹ ^ (i + 1) *
        √(Real.log (externalCoveringNumber (R * 2⁻¹ ^ (i + 1)) values(f, z)).toNat)) / n : ℝ) :
          EReal) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  have htop : externalCoveringNumber R values(f, z) ≠ ⊤ :=
    ne_top_of_le_ne_top ENat.one_ne_top h1
  let r (i : ℕ) : ℝ≥0 := R * 2⁻¹ ^ i
  have hr (i : ℕ) : r i ≠ 0 := by positivity
  have hfin (i : ℕ) := externalCoveringNumber_ne_top_of_ne_top htop (hr i)
  let k (i : ℕ) : ℕ := (externalCoveringNumber (r i) values(f, z)).toNat
  choose C hcard hC using fun i ↦ exists_cover (hfin i)
  choose π hπC hπ using hC
  have hpos (i : ℕ) : 0 < (C i).card := Finset.card_pos.2 ⟨_, hπC i hT.some⟩
  have hk0 : k 0 ≤ 1 := by
    refine ENat.toNat_le_of_le_natCast ?_
    simpa [r] using h1
  have : Subsingleton (C 0) := Finset.card_le_one_iff_subsingleton_coe.1 ((hcard 0).trans hk0)
  refine (empiricalRademacherComplexity_comp_right f z id).symm.trans_le
    ((empiricalRademacherComplexity_le_of_chain (f := fun t i ↦ f t (z i)) (z := id)
    (S := fun i ↦ C i) (g := fun _ v i ↦ (v : EuclideanSpace ℝ (Fin n)) i) (a := fun i ↦ r i)
    (fun i t ↦ ⟨π i t, hπC i t⟩) (fun i t ↦ (sqrt_sum_sq_eq_dist t _).trans_le (hπ i t)) N).trans
    (EReal.coe_le_coe_iff.2 ?_))
  rw [Finset.mul_sum]
  refine div_le_div_of_nonneg_right (add_le_add (by simp [r])
    (Finset.sum_le_sum fun i _ ↦ ?_)) n.cast_nonneg
  · have hmono : k i ≤ k (i + 1) := ENat.toNat_le_toNat (externalCoveringNumber_anti (by
      simp only [r, pow_succ]
      exact mul_le_mul_right (mul_le_of_le_one_right' (by norm_num)) R)) (hfin _)
    have hlog : √(2 * Real.log (Fintype.card (C (i + 1)) * Fintype.card (C i))) ≤
        2 * √(Real.log (k (i + 1))) := by
      have h4 : 2 * √(Real.log (k (i + 1))) = √(2 * Real.log (k (i + 1) * k (i + 1))) := by
        have h : 2 * Real.log (k (i + 1) * k (i + 1) : ℝ) = 2 ^ 2 * Real.log (k (i + 1)) := by
          rw [← pow_two, Real.log_pow]
          push_cast
          ring
        rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
      have := hpos i
      have := hpos (i + 1)
      rw [h4, Fintype.card_coe, Fintype.card_coe]
      gcongr
      · exact hcard (i + 1)
      · exact (hcard i).trans hmono
    have hsum : ((r (i + 1) : ℝ≥0) : ℝ) + r i = 3 * (R * 2⁻¹ ^ (i + 1)) := by
      simp only [r, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat, pow_succ]
      ring
    calc _ ≤ 3 * (R * 2⁻¹ ^ (i + 1)) * (2 * √(Real.log (k (i + 1)))) := by
          rw [hsum]
          exact mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring

/-- **Dudley's entropy integral with a cutoff.** Let the set `U` of the vectors of values be in a
ball of radius `R`. In other words, its external covering number at the scale `R` is at most `1`.
Then for every `α > 0` the empirical Rademacher complexity is at most
`(4 α √n + 12 ∫ √(log N(β)) dβ) / n` with the integral over `α < β ≤ R / 2`. -/
theorem empiricalRademacherComplexity_le_setIntegral_externalCoveringNumber {R : ℝ≥0} (hR : R ≠ 0)
    (h1 : externalCoveringNumber R values(f, z) ≤ 1) {α : ℝ} (hα : 0 < α) :
    empiricalRademacherComplexity f z ≤ (((4 * α * √n + 12 * ∫ β in Ioc α (R / 2 : ℝ),
      √(Real.log (externalCoveringNumber β.toNNReal values(f, z)).toNat)) / n : ℝ) : EReal) := by
  let F (β : ℝ) : ℝ := √(Real.log (externalCoveringNumber β.toNNReal values(f, z)).toNat)
  have hR₀ : (0 : ℝ) < R := by positivity
  have hF : AntitoneOn F (Ioi 0) := fun x hx y _ hxy ↦ by
    have hle := ENat.toNat_le_toNat (externalCoveringNumber_anti (A := values(f, z))
      (Real.toNNReal_le_toNNReal hxy)) (externalCoveringNumber_ne_top_of_ne_top
        (ne_top_of_le_ne_top ENat.one_ne_top h1) (Real.toNNReal_pos.2 hx).ne')
    rcases Nat.eq_zero_or_pos (externalCoveringNumber y.toNNReal values(f, z)).toNat with h | h
    · simp [F, h]
    · exact Real.sqrt_le_sqrt (Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hle))
  have hF₀ (β : ℝ) : 0 ≤ F β := Real.sqrt_nonneg _
  have hex : ∃ k : ℕ, R * 2⁻¹ ^ (k + 2) < α := by
    have h : Tendsto (fun k : ℕ ↦ (R : ℝ) * 2⁻¹ ^ (k + 2)) atTop (𝓝 (R * 0)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 2)).const_mul _
    rw [mul_zero] at h
    exact (h.eventually_lt_const hα).exists
  obtain ⟨N, hN, hmin⟩ : ∃ N : ℕ, (R : ℝ) * 2⁻¹ ^ (N + 2) < α ∧
      (N = 0 ∨ α ≤ R * 2⁻¹ ^ (N + 1)) := by
    classical
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases h : Nat.find hex with _ | m
    · exact Or.inl rfl
    · exact Or.inr (not_lt.1 (Nat.find_min hex (h ▸ m.lt_succ_self)))
  refine (empiricalRademacherComplexity_le_sum_externalCoveringNumber hR h1 N).trans
    (EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_right (add_le_add ?_ ?_) n.cast_nonneg))
  · exact mul_le_mul_of_nonneg_right (by linear_combination 4 * hN) (Real.sqrt_nonneg _)
  · have hval (i : ℕ) : (R / 2 * 2⁻¹ ^ i : ℝ) = R * 2⁻¹ ^ (i + 1) := by ring
    have hval' (i : ℕ) : (R * 2⁻¹ ^ (i + 1) : ℝ).toNNReal = R * 2⁻¹ ^ (i + 1) := by
      exact_mod_cast Real.toNNReal_coe (r := R * 2⁻¹ ^ (i + 1))
    have hsum := hF.mul_sum_range_geometric_mul_le_intervalIntegral (half_pos hR₀)
      (a := 2⁻¹) (by norm_num) (by norm_num) N
    have hint : ∫ x in (R / 2 * 2⁻¹ ^ N : ℝ)..(R / 2), F x ≤ ∫ x in Ioc α (R / 2 : ℝ), F x := by
      rcases hmin with rfl | hmin
      · simpa using setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hF₀ x
      · rw [intervalIntegral.integral_of_le (mul_le_of_le_one_right (half_pos hR₀).le
          (pow_le_one₀ (by norm_num) (by norm_num)))]
        refine setIntegral_mono_set ?_ (ae_of_all _ hF₀)
          (ae_of_all _ (Set.Ioc_subset_Ioc_left ?_))
        · exact (AntitoneOn.integrableOn_isCompact isCompact_Icc
            (hF.mono fun x hx ↦ hα.trans_le hx.1)).mono_set Ioc_subset_Icc_self
        · linear_combination hmin
    simp only [F, hval, hval'] at hsum hint ⊢
    linarith

/-- Covering numbers with a logarithm of at most `K ^ 2 / β ^ 2`, for `K > 0`. -/
private theorem le_of_log_externalCoveringNumber_le_of_pos {K : ℝ≥0} (hK : 0 < K) (hn : 0 < n)
    (h : ∀ β : ℝ≥0, β ≠ 0 → ∃ m : ℕ, externalCoveringNumber β values(f, z) ≤ m ∧
      Real.log m ≤ K ^ 2 / β ^ 2) :
    empiricalRademacherComplexity f z ≤
      ((12 * K * (1 + Real.posLog (√n / 3)) / n : ℝ) : EReal) := by
  have hK₀ : (0 : ℝ) < K := hK
  have h1 : externalCoveringNumber (2 * K) values(f, z) ≤ 1 := by
    obtain ⟨m, hm, hlog⟩ := h (2 * K) (by positivity)
    refine hm.trans ?_
    have hlog' : Real.log m ≤ 1 / 4 := hlog.trans_eq (by push_cast; field_simp; norm_num)
    by_contra! hm1
    have h2 : 2 ≤ m := by exact_mod_cast Order.add_one_le_of_lt hm1
    have := Real.log_le_log two_pos (Nat.cast_le (α := ℝ).2 h2)
    linarith [Real.log_two_gt_d9]
  have hn₀ : 0 < √(n : ℝ) := by positivity
  have hα : 0 < 3 * K / √n := by positivity
  refine (empiricalRademacherComplexity_le_setIntegral_externalCoveringNumber
    (R := 2 * K) (by positivity) h1 hα).trans (EReal.coe_le_coe_iff.2 ?_)
  have hF (β : ℝ) (hβ : 0 < β) :
      √(Real.log (externalCoveringNumber β.toNNReal values(f, z)).toNat) ≤ K * (1 / β) := by
    obtain ⟨m, hm, hlog⟩ := h β.toNNReal (Real.toNNReal_pos.2 hβ).ne'
    rw [Real.coe_toNNReal β hβ.le, ← div_pow] at hlog
    rw [mul_one_div]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hle : (externalCoveringNumber β.toNNReal values(f, z)).toNat ≤ m :=
      ENat.toNat_le_of_le_natCast hm
    rcases Nat.eq_zero_or_pos (externalCoveringNumber β.toNNReal values(f, z)).toNat with h0 | h0
    · rw [h0]
      simpa using sq_nonneg (K / β : ℝ)
    · exact (Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)).trans hlog
  have hint : ∫ β in Ioc (3 * K / √n : ℝ) ((2 * K : ℝ≥0) / 2 : ℝ),
      √(Real.log (externalCoveringNumber β.toNNReal values(f, z)).toNat) ≤
        K * Real.posLog (√n / 3) := by
    have hRK : ((2 * K : ℝ≥0) / 2 : ℝ) = K := by push_cast; ring
    rw [hRK]
    rcases le_total (3 * K / √n : ℝ) K with hle | hle
    · have hcont : ContinuousOn (fun β : ℝ ↦ K * (1 / β)) (Icc (3 * K / √n : ℝ) K) :=
        continuousOn_const.mul (continuousOn_const.div continuousOn_id
          fun β hβ ↦ (hα.trans_le hβ.1).ne')
      refine (setIntegral_mono_of_nonneg (fun β _ ↦ Real.sqrt_nonneg _)
        (fun β (hβ : β ∈ Ioc (3 * K / √n : ℝ) K) ↦ hF β (hα.trans hβ.1))
        (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).trans ?_
      rw [← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul,
        integral_one_div_of_pos hα hK₀]
      have hdiv : (K / (3 * K / √n) : ℝ) = √n / 3 := by field_simp
      rw [hdiv]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hK₀.le
    · rw [Ioc_eq_empty hle.not_gt, setIntegral_empty]
      exact mul_nonneg hK₀.le Real.posLog_nonneg
  gcongr
  have h4 : 4 * (3 * K / √n) * √n = 12 * K := by field_simp; norm_num
  linarith

/-- **Covering numbers of quadratic exponential growth.** Let the external covering numbers of the
set of the vectors of values be finite, with a logarithm of at most `K ^ 2 / β ^ 2` at every scale
`β > 0`. Then the empirical Rademacher complexity is at most `12 K (1 + log⁺ (√n / 3)) / n`. -/
theorem empiricalRademacherComplexity_le_of_log_externalCoveringNumber_le {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ β : ℝ≥0, β ≠ 0 → ∃ m : ℕ, externalCoveringNumber β values(f, z) ≤ m ∧
      Real.log m ≤ K ^ 2 / β ^ 2) :
    empiricalRademacherComplexity f z ≤
      ((12 * K * (1 + Real.posLog (√n / 3)) / n : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hlim : Tendsto (fun e : ℝ ↦ ((12 * (K + e) * (1 + Real.posLog (√n / 3)) / n : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 ((12 * (K + 0) * (1 + Real.posLog (√n / 3)) / n : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp (by fun_prop)).continuousWithinAt
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun e he ↦ ?_)
  have he₀ : 0 < K + e := add_pos_of_nonneg_of_pos hK he
  refine le_of_log_externalCoveringNumber_le_of_pos (K := NNReal.mk (K + e) he₀.le) he₀ hn
    fun β hβ ↦ ?_
  obtain ⟨m, hm, hlog⟩ := h β hβ
  refine ⟨m, hm, hlog.trans ?_⟩
  have : (0 : ℝ) ≤ e := he.le
  rw [NNReal.coe_mk]
  gcongr
  linarith

end TauCeti
