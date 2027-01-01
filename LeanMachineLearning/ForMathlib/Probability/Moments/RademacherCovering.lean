/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Statistics.Learning.Rademacher.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.GeometricRiemannSum
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherComplexityOperations
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Rademacher complexity and covering numbers

Let `U` be the set of the vectors of values `(f t (z i))_i` of a class on a sample of size `n`, in
the Euclidean space. The empirical Rademacher complexity of the class is bounded by the covering
numbers of `U`. The classes are arbitrary, and the centers of the covers are in `U`.

* `TauCeti.empiricalRademacherComplexity_add_le`: subadditivity.
* `TauCeti.empiricalRademacherComplexity_le_add_of_approx`: approximation by another class.
* `TauCeti.empiricalRademacherComplexity_le_of_coveringNumber`: a bound with one scale.
* `TauCeti.empiricalRademacherComplexity_le_of_chain`: chaining, for finite classes at every scale.
* `TauCeti.empiricalRademacherComplexity_le_sum_coveringNumber`: the sum over dyadic scales.
* `TauCeti.empiricalRademacherComplexity_le_setIntegral_coveringNumber`: Dudley's entropy integral,
  without the scales smaller than a given number.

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

/-- The Euclidean norm of the difference of two vectors of values. -/
private lemma dist_values_eq (f : T → Z → ℝ) (g : S → Z → ℝ) (z : Fin n → Z) (t : T) (s : S) :
    dist (WithLp.toLp 2 fun i ↦ f t (z i) : EuclideanSpace ℝ (Fin n))
      (WithLp.toLp 2 fun i ↦ g s (z i)) = √(∑ i, (f t (z i) - g s (z i)) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]

/-- A minimal cover of the set of the vectors of values, by members of the class. -/
private theorem exists_cover {ε : ℝ≥0} (h : coveringNumber ε values(f, z) ≠ ⊤) :
    ∃ c : Fin (coveringNumber ε values(f, z)).toNat → T,
      ∀ t, ∃ s, √(∑ i, (f t (z i) - f (c s) (z i)) ^ 2) ≤ ε := by
  obtain ⟨C, hCU, hCf, hC, hcard⟩ := exists_set_encard_eq_coveringNumber h
  have : Fintype C := hCf.fintype
  have hk : Fintype.card C = (coveringNumber ε values(f, z)).toNat := by
    rw [← hcard, ← Set.coe_fintypeCard, ENat.toNat_natCast]
  let e : C ≃ Fin (coveringNumber ε values(f, z)).toNat := Fintype.equivFinOfCardEq hk
  choose c hc using fun v : C ↦ hCU v.property
  refine ⟨fun s ↦ c (e.symm s), fun t ↦ ?_⟩
  obtain ⟨v, hv, hdist⟩ := hC (mem_range_self t)
  refine ⟨e ⟨v, hv⟩, ?_⟩
  have h₁ : WithLp.toLp 2 (fun i ↦ f (c ⟨v, hv⟩) (z i)) = v := hc ⟨v, hv⟩
  simp only [e.symm_apply_apply]
  rw [← dist_values_eq f f z t, h₁]
  exact edist_le_coe.1 hdist

/-- The covering numbers of a bounded set of vectors of values are finite. -/
private theorem coveringNumber_values_ne_top {R : ℝ} (hR : ∀ t, √(∑ i, f t (z i) ^ 2) ≤ R)
    {ε : ℝ≥0} (hε : ε ≠ 0) : coveringNumber ε values(f, z) ≠ ⊤ := by
  refine TotallyBounded.coveringNumber_ne_top (TotallyBounded.subset subset_closure
    (Bornology.IsBounded.isCompact_closure ?_).totallyBounded) hε
  refine isBounded_iff_forall_norm_le.2 ⟨R, forall_mem_range.2 fun t ↦ ?_⟩
  simpa [EuclideanSpace.norm_eq] using hR t

/-- If one covering number of the set of vectors of values is finite, then all covering numbers at
positive scales are. -/
private theorem coveringNumber_ne_top_of_ne_top {R : ℝ≥0} (h : coveringNumber R values(f, z) ≠ ⊤)
    {ε : ℝ≥0} (hε : ε ≠ 0) : coveringNumber ε values(f, z) ≠ ⊤ := by
  obtain ⟨c, hc⟩ := exists_cover h
  refine coveringNumber_values_ne_top (R := R + ∑ s,
    ‖(WithLp.toLp 2 fun i ↦ f (c s) (z i) : EuclideanSpace ℝ (Fin n))‖) (fun t ↦ ?_) hε
  obtain ⟨s, hs⟩ := hc t
  have h := norm_le_norm_sub_add (WithLp.toLp 2 fun i ↦ f t (z i) : EuclideanSpace ℝ (Fin n))
    (WithLp.toLp 2 fun i ↦ f (c s) (z i))
  have h₂ : ‖(WithLp.toLp 2 fun i ↦ f t (z i) : EuclideanSpace ℝ (Fin n))‖ =
      √(∑ i, f t (z i) ^ 2) := by simp [EuclideanSpace.norm_eq]
  rw [← dist_eq_norm, dist_values_eq f f z, h₂] at h
  exact h.trans (add_le_add hs (Finset.single_le_sum (f := fun s ↦
    ‖(WithLp.toLp 2 fun i ↦ f (c s) (z i) : EuclideanSpace ℝ (Fin n))‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ s)))

/-- **One scale.** If the vectors of values have Euclidean norm at most `R`, then for every `ε > 0`
the empirical Rademacher complexity is at most `(ε √n + R √(2 log N(ε))) / n`, where `N(ε)` is the
covering number of the set of the vectors of values. -/
theorem empiricalRademacherComplexity_le_of_coveringNumber {R : ℝ} {ε : ℝ≥0} (hε : ε ≠ 0)
    (hR : ∀ t, √(∑ i, f t (z i) ^ 2) ≤ R) :
    empiricalRademacherComplexity f z ≤ (((ε * √n +
      R * √(2 * Real.log (coveringNumber ε values(f, z)).toNat)) / n : ℝ) : EReal) := by
  obtain ⟨c, hc⟩ := exists_cover (coveringNumber_values_ne_top hR hε)
  refine (empiricalRademacherComplexity_le_add_of_approx (g := fun s ↦ f (c s)) hc).trans ?_
  rw [add_comm, add_div, EReal.coe_add]
  gcongr
  simpa only [Fintype.card_fin] using
    empiricalRademacherComplexity_le_massart (fun s ↦ f (c s)) z R fun s ↦ hR (c s)

/-- **Dyadic scales.** Let the set `U` of the vectors of values have the covering number at most `1`
at the scale `R`. For example `U` contains `0` and is in the ball of radius `R`. Then for every `N`
the empirical Rademacher complexity is at most
`(R 2⁻ᴺ √n + 6 R ∑ 2⁻ⁱ √(log N(R 2⁻ⁱ))) / n` with the sum over `1 ≤ i ≤ N`. -/
theorem empiricalRademacherComplexity_le_sum_coveringNumber {R : ℝ≥0} (hR : R ≠ 0)
    (h1 : coveringNumber R values(f, z) ≤ 1) (N : ℕ) :
    empiricalRademacherComplexity f z ≤ (((R * 2⁻¹ ^ N * √n + 6 * ∑ i ∈ Finset.range N,
      R * 2⁻¹ ^ (i + 1) * √(Real.log (coveringNumber (R * 2⁻¹ ^ (i + 1)) values(f, z)).toNat)) / n :
        ℝ) : EReal) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  have htop : coveringNumber R values(f, z) ≠ ⊤ := ne_top_of_le_ne_top ENat.one_ne_top h1
  let r (i : ℕ) : ℝ≥0 := R * 2⁻¹ ^ i
  have hr (i : ℕ) : r i ≠ 0 := by positivity
  have hfin (i : ℕ) := coveringNumber_ne_top_of_ne_top htop (hr i)
  let k (i : ℕ) : ℕ := (coveringNumber (r i) values(f, z)).toNat
  choose c hc using fun i ↦ exists_cover (hfin i)
  choose π hπ using hc
  have hk0 : k 0 ≤ 1 := by
    refine ENat.toNat_le_of_le_natCast ?_
    simpa [r] using h1
  have : Subsingleton (Fin (k 0)) := Fin.subsingleton_iff_le_one.2 hk0
  refine (empiricalRademacherComplexity_le_of_chain (S := fun i ↦ Fin (k i))
    (g := fun i s ↦ f (c i s)) (a := fun i ↦ r i) π hπ N).trans (EReal.coe_le_coe_iff.2 ?_)
  rw [Finset.mul_sum]
  refine div_le_div_of_nonneg_right (add_le_add (by simp [r])
    (Finset.sum_le_sum fun i _ ↦ ?_)) n.cast_nonneg
  · have hpos (i : ℕ) : 0 < k i := Fin.pos (π i hT.some)
    have hmono : k i ≤ k (i + 1) := ENat.toNat_le_toNat (coveringNumber_anti (by
      simp only [r, pow_succ]
      exact mul_le_mul_right (mul_le_of_le_one_right' (by norm_num)) R)) (hfin _)
    have hlog : √(2 * Real.log (Fintype.card (Fin (k (i + 1))) * Fintype.card (Fin (k i)))) ≤
        2 * √(Real.log (k (i + 1))) := by
      have h4 : 2 * √(Real.log (k (i + 1))) = √(2 * Real.log (k (i + 1) * k (i + 1))) := by
        rw [← pow_two, Real.log_pow, Nat.cast_ofNat, ← mul_assoc, Real.sqrt_mul (by norm_num),
          Real.sqrt_mul_self zero_le_two]
      have := hpos i
      have := hpos (i + 1)
      rw [h4, Fintype.card_fin, Fintype.card_fin]
      gcongr
    have hsum : ((r (i + 1) : ℝ≥0) : ℝ) + r i = 3 * (R * 2⁻¹ ^ (i + 1)) := by
      simp only [r, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat, pow_succ]
      ring
    calc _ ≤ 3 * (R * 2⁻¹ ^ (i + 1)) * (2 * √(Real.log (k (i + 1)))) := by
          rw [hsum]
          exact mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring

/-- **Dudley's entropy integral with a cutoff.** Let the set `U` of the vectors of values have the
covering number at most `1` at the scale `R`. For example `U` contains `0` and is in the ball of
radius `R`. Then for every `α > 0` the empirical Rademacher complexity is at most
`(4 α √n + 12 ∫ √(log N(β)) dβ) / n` with the integral over `α < β ≤ R / 2`. -/
theorem empiricalRademacherComplexity_le_setIntegral_coveringNumber {R : ℝ≥0} (hR : R ≠ 0)
    (h1 : coveringNumber R values(f, z) ≤ 1) {α : ℝ} (hα : 0 < α) :
    empiricalRademacherComplexity f z ≤ (((4 * α * √n + 12 * ∫ β in Ioc α (R / 2 : ℝ),
      √(Real.log (coveringNumber β.toNNReal values(f, z)).toNat)) / n : ℝ) : EReal) := by
  let F (β : ℝ) : ℝ := √(Real.log (coveringNumber β.toNNReal values(f, z)).toNat)
  have hR₀ : (0 : ℝ) < R := by positivity
  have hF : AntitoneOn F (Ioi 0) := fun x hx y _ hxy ↦ by
    have hle := ENat.toNat_le_toNat (coveringNumber_anti (A := values(f, z))
      (Real.toNNReal_le_toNNReal hxy)) (coveringNumber_ne_top_of_ne_top
        (ne_top_of_le_ne_top ENat.one_ne_top h1) (Real.toNNReal_pos.2 hx).ne')
    rcases Nat.eq_zero_or_pos (coveringNumber y.toNNReal values(f, z)).toNat with h | h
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
  refine (empiricalRademacherComplexity_le_sum_coveringNumber hR h1 N).trans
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

end TauCeti
