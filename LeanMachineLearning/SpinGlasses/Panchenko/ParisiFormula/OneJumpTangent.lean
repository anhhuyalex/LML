/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OneJumpSecondMoment
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightTangent

/-!
# The tangent of the Parisi recursion at the replica-symmetric weights

Let the terminal function `f` be convex. This file proves the inequality of the tangent at the
weights with one jump at the time `c`, without an error term: if a recursion has the weight `ζ p` on
the time interval `[τ p, τ (p + 1)]`, and `g` is the second moment of the derivative for the weights
with one jump (`oneJumpSecondMoment`), then
`U_ζ ≥ U_c + (∑ p, ζ p * ∫ g over [τ p, τ (p + 1)] - ∫ g over [c, T]) / 2`.
The inequality `tangent_sub_le_parisiRecursion` has an error that is quadratic in the lengths of the
levels. A subdivision of every level into two halves does not change the recursion, and it halves
the error. The same subdivision, at other points, makes `c` the start of a level.

## Main results

* `SpinGlasses.parisiRecursion_eq_of_subdivision`: a subdivision of the levels does not change the
  recursion.
* `SpinGlasses.oneJump_tangent_le_parisiRecursion`: the inequality of the tangent.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ L T c : ℝ} {N j : ℕ} {τ σ ζ : ℕ → ℝ}

/-- **A subdivision of every level into two levels** with the same weight does not change the
recursion. -/
theorem parisiRecursion_eq_of_subdivision (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|) :
    ∀ {r : ℕ} {ζ δ ζ' δ' : ℕ → ℝ}, (∀ p < r, ζ' (2 * p) = ζ p ∧ ζ' (2 * p + 1) = ζ p) →
      (∀ p < r, δ p ^ 2 = δ' (2 * p) ^ 2 + δ' (2 * p + 1) ^ 2) →
        parisiRecursion f (2 * r) ζ' δ' = parisiRecursion f r ζ δ
  | 0, _, _, _, _, _, _ => rfl
  | r + 1, ζ, δ, ζ', δ', hζ, hδ => funext fun x => by
    have h := parisiRecursion_eq_of_subdivision hf hO (r := r) (ζ := fun p => ζ (p + 1))
      (δ := fun p => δ (p + 1)) (ζ' := fun p => ζ' (p + 2)) (δ' := fun p => δ' (p + 2))
      (fun p hp => hζ _ (Nat.succ_lt_succ hp)) fun p hp => hδ _ (Nat.succ_lt_succ hp)
    have hm := measurable_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hO' := isBigO_parisiRecursion hf hO r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have h1 := hζ 0 r.succ_pos
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring]
    simp only [parisiRecursion_succ, h1.1, show ζ' (0 + 1) = ζ 0 from h1.2, add_assoc,
      Nat.reduceAdd, h]
    simp only [← add_assoc]
    exact logMeanExp_logMeanExp_comp_gaussianReal hm (hδ 0 r.succ_pos)
      (fun _ => integrable_comp_gaussianReal_of_isBigO hm hO' x _)
      (integrable_exp_mul_comp_gaussianReal_of_isBigO hm hO' _ x _)

/-- A sum over an even number of terms, in pairs. -/
private theorem sum_range_two_mul (F : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ Finset.range (2 * n), F p = ∑ p ∈ Finset.range n, (F (2 * p) + F (2 * p + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, add_assoc]

/-- The times of the subdivided levels: the level `p`, which starts at the time `τ p`, is divided
at the time `σ p`. -/
private noncomputable def subdividedTime (τ σ : ℕ → ℝ) (P : ℕ) : ℝ :=
  if P % 2 = 0 then τ (P / 2) else σ (P / 2)

private theorem subdividedTime_two_mul (τ σ : ℕ → ℝ) (p : ℕ) :
    subdividedTime τ σ (2 * p) = τ p := by
  rw [subdividedTime, ite_eq_left (by omega), show 2 * p / 2 = p by omega]

private theorem subdividedTime_two_mul_add_one (τ σ : ℕ → ℝ) (p : ℕ) :
    subdividedTime τ σ (2 * p + 1) = σ p := by
  rw [subdividedTime, ite_eq_right (by omega), show (2 * p + 1) / 2 = p by omega]

private theorem subdividedTime_two_mul_add_two (τ σ : ℕ → ℝ) (p : ℕ) :
    subdividedTime τ σ (2 * p + 1 + 1) = τ (p + 1) :=
  subdividedTime_two_mul τ σ (p + 1)

private theorem subdividedTime_le_succ (hσ : ∀ p < N, σ p ∈ Icc (τ p) (τ (p + 1))) {P : ℕ}
    (hP : P < 2 * N) : subdividedTime τ σ P ≤ subdividedTime τ σ (P + 1) := by
  obtain ⟨p, rfl | rfl⟩ := P.even_or_odd'
  · rw [subdividedTime_two_mul, subdividedTime_two_mul_add_one]
    exact (hσ p (by omega)).1
  · rw [subdividedTime_two_mul_add_one, subdividedTime_two_mul_add_two]
    exact (hσ p (by omega)).2

/-- The recursion of the subdivided levels. -/
private theorem parisiRecursion_subdividedTime (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (hσ : ∀ p < N, σ p ∈ Icc (τ p) (τ (p + 1))) (ζ : ℕ → ℝ) :
    parisiRecursion f (2 * N) (fun P => ζ (P / 2))
        (fun P => √(subdividedTime τ σ (P + 1) - subdividedTime τ σ P)) =
      parisiRecursion f N ζ fun p => √(τ (p + 1) - τ p) := by
  refine parisiRecursion_eq_of_subdivision hf hO (fun p _ => ⟨?_, ?_⟩) fun p hp => ?_
  · rw [show 2 * p / 2 = p by omega]
  · rw [show (2 * p + 1) / 2 = p by omega]
  · obtain ⟨h4, h5⟩ := hσ p hp
    rw [subdividedTime_two_mul, subdividedTime_two_mul_add_one, subdividedTime_two_mul_add_two,
      Real.sq_sqrt (sub_nonneg.2 h4), Real.sq_sqrt (sub_nonneg.2 h5),
      Real.sq_sqrt (sub_nonneg.2 (h4.trans h5))]
    ring

/-- The weighted integrals over the subdivided levels. -/
private theorem sum_mul_integral_subdividedTime {g : ℝ → ℝ}
    (hσ : ∀ p < N, σ p ∈ Icc (τ p) (τ (p + 1)))
    (hg : ∀ p < N, IntervalIntegrable g volume (τ p) (τ (p + 1))) (w : ℕ → ℝ) :
    ∑ P ∈ Finset.range (2 * N), w (P / 2) *
        ∫ t in subdividedTime τ σ P..subdividedTime τ σ (P + 1), g t =
      ∑ p ∈ Finset.range N, w p * ∫ t in τ p..τ (p + 1), g t := by
  rw [sum_range_two_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp := Finset.mem_range.1 hp
  have hm : σ p ∈ uIcc (τ p) (τ (p + 1)) := Icc_subset_uIcc (hσ p hp)
  rw [subdividedTime_two_mul, subdividedTime_two_mul_add_one, subdividedTime_two_mul_add_two,
    show 2 * p / 2 = p by omega, show (2 * p + 1) / 2 = p by omega, ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals
      ((hg p hp).mono_set (uIcc_subset_uIcc_left hm))
      ((hg p hp).mono_set (uIcc_subset_uIcc_right hm))]

/-- The times of the levels are nondecreasing. -/
private theorem time_le_time (hτ : ∀ p < N, τ p ≤ τ (p + 1)) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ N) : τ a ≤ τ b := by
  have := sum_range_sq_sqrt_sub hτ a (b - a) (by omega)
  rw [Nat.add_sub_cancel' hab] at this
  linarith [Finset.sum_nonneg fun p (_ : p ∈ Finset.range (b - a)) =>
    sq_nonneg √(τ (a + p + 1) - τ (a + p))]

/-- The second moment is interval integrable. -/
theorem intervalIntegrable_oneJumpSecondMoment (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (hc : c ∈ Icc 0 T) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    IntervalIntegrable (oneJumpSecondMoment f T c) volume a b :=
  ((continuousOn_oneJumpSecondMoment hf hD hf' hD₂ hL hc).mono
    (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- The integral of the second moment over a short interval. -/
private theorem integral_oneJumpSecondMoment_sub_mem_Icc (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (hc : c ∈ Icc 0 T) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (∫ t in a..b, oneJumpSecondMoment f T c t) - (b - a) * oneJumpSecondMoment f T c a ∈
      Icc 0 (L ^ 2 * (b - a) ^ 2) := by
  have hi := intervalIntegrable_oneJumpSecondMoment hf hD hf' hD₂ hL hc ⟨ha, hab.trans hb⟩
    ⟨ha.trans hab, hb⟩
  have h1 := intervalIntegral.integral_mono_on hab intervalIntegrable_const hi fun t ht =>
    sub_nonneg.1 (oneJumpSecondMoment_sub_mem_Icc hf hD hf' hD₂ hL hc ha ht.1 (ht.2.trans hb)).1
  have h2 := intervalIntegral.integral_mono_on hab hi (intervalIntegrable_const
    (c := oneJumpSecondMoment f T c a + L ^ 2 * (b - a))) fun t ht => by
      have := (oneJumpSecondMoment_sub_mem_Icc hf hD hf' hD₂ hL hc ha ht.1 (ht.2.trans hb)).2
      linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (sq_nonneg L)]
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  constructor <;> linarith

/-- The algebra for one level: the difference between the left end point and the integral, and the
error of the tangent inequality. -/
private theorem level_term_le {z z₀ m l I G : ℝ} (hm : 0 < m) (hz : z ∈ Icc m 1)
    (hz₀ : z₀ ∈ Icc (0 : ℝ) 1) (hl : 0 ≤ l) (hI : I - l * G ∈ Icc 0 (L ^ 2 * l ^ 2)) :
    (z - z₀) / 2 * I - L ^ 2 * (1 / 2 + 1 / (2 * m)) * l ^ 2 ≤
      (z - z₀) / 2 * √l ^ 2 * G - z₀ ^ 2 / (2 * z) * (√l ^ 4 * L ^ 2) := by
  have h1 : √l ^ 4 = l ^ 2 := by rw [show √l ^ 4 = (√l ^ 2) ^ 2 by ring, Real.sq_sqrt hl]
  have h2 : z₀ ^ 2 / (2 * z) ≤ 1 / (2 * m) := div_le_div₀ zero_le_one
    (pow_le_one₀ hz₀.1 hz₀.2) (by linarith) (by linarith [hz.1])
  have h3 : (z - z₀) / 2 * (I - l * G) ≤ 1 / 2 * (L ^ 2 * l ^ 2) :=
    mul_le_mul (by linarith [hz.2, hz₀.1]) hI.2 hI.1 (by norm_num)
  rw [h1, Real.sq_sqrt hl]
  linarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ l ^ 2 * L ^ 2)]

/-- The inequality of the tangent with an error that is quadratic in the lengths of the levels. -/
private theorem oneJump_tangent_sub_le_parisiRecursion (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hc : ConvexOn ℝ univ f)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (hτ : ∀ p < N, τ p ≤ τ (p + 1)) (h0 : τ 0 = 0) (hj : j ≤ N) {m : ℝ} (hm : 0 < m)
    (hζ : ∀ p < N, ζ p ∈ Icc m 1) :
    parisiRecursion f N (fun p => if p < j then 0 else 1) (fun p => √(τ (p + 1) - τ p)) 0 +
        ∑ p ∈ Finset.range N, (ζ p - if p < j then 0 else 1) / 2 *
          (∫ t in τ p..τ (p + 1), oneJumpSecondMoment f (τ N) (τ j) t) -
        L ^ 2 * (1 / 2 + 1 / (2 * m)) * ∑ p ∈ Finset.range N, (τ (p + 1) - τ p) ^ 2 ≤
      parisiRecursion f N ζ (fun p => √(τ (p + 1) - τ p)) 0 := by
  have h := tangent_sub_le_parisiRecursion hf hD hf' hD₂ hc hL (ζ₀ := fun p => if p < j then 0
    else 1) (fun p => √(τ (p + 1) - τ p)) (fun p hp => hm.trans_le (hζ p hp).1)
      (fun p _ => by split_ifs <;> simp) 0 0
  refine le_trans ?_ h
  rw [sub_self, mul_zero, add_zero, add_sub_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine add_le_add_right (Finset.sum_le_sum fun p hp => ?_) _
  have hp := Finset.mem_range.1 hp
  have hz₀ : (if p < j then 0 else 1 : ℝ) ∈ Icc (0 : ℝ) 1 := by split_ifs <;> simp
  have hmono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) := time_le_time hτ hab hb
  refine level_term_le hm (hζ p hp) hz₀ (sub_nonneg.2 (hτ p hp)) ?_
  by_cases hcase : p < j ∧ τ p < τ j ∨ j ≤ p ∧ τ j ≤ τ p
  · rw [parisiDerivSecondMoment_eq_oneJumpSecondMoment hf hD hτ h0 hj hp.le hcase]
    exact integral_oneJumpSecondMoment_sub_mem_Icc hf hD hf' hD₂ hL
      ⟨h0 ▸ hmono j.zero_le hj, hmono hj le_rfl⟩ (h0 ▸ hmono p.zero_le hp.le) (hτ p hp)
      (hmono hp le_rfl)
  · have hpj : p < j := by
      by_contra h'
      exact hcase (.inr ⟨not_lt.1 h', hmono (not_lt.1 h') hp.le⟩)
    have h1 : τ (p + 1) = τ p := le_antisymm ((hmono hpj hj).trans
      (not_lt.1 fun h' => hcase (.inl ⟨hpj, h'⟩))) (hτ p hp)
    simp [h1]

/-- The error of the tangent inequality is halved by a subdivision, so it is arbitrarily small. -/
private theorem oneJump_tangent_sub_div_two_pow_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hc : ConvexOn ℝ univ f)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L) {m : ℝ} (hm : 0 < m) :
    ∀ (k : ℕ) {N j : ℕ} {τ ζ : ℕ → ℝ}, (∀ p < N, τ p ≤ τ (p + 1)) → τ 0 = 0 → j ≤ N →
      (∀ p < N, ζ p ∈ Icc m 1) →
      parisiRecursion f N (fun p => if p < j then 0 else 1) (fun p => √(τ (p + 1) - τ p)) 0 +
          ∑ p ∈ Finset.range N, (ζ p - if p < j then 0 else 1) / 2 *
            (∫ t in τ p..τ (p + 1), oneJumpSecondMoment f (τ N) (τ j) t) -
          L ^ 2 * (1 / 2 + 1 / (2 * m)) / 2 ^ k *
            ∑ p ∈ Finset.range N, (τ (p + 1) - τ p) ^ 2 ≤
        parisiRecursion f N ζ (fun p => √(τ (p + 1) - τ p)) 0
  | 0, _, _, _, _, hτ, h0, hj, hζ => by
    simpa using oneJump_tangent_sub_le_parisiRecursion hf hD hf' hD₂ hc hL hτ h0 hj hm hζ
  | k + 1, N, j, τ, ζ, hτ, h0, hj, hζ => by
    have hmO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
    have hmid (p : ℕ) (hp : p < N) : (τ p + τ (p + 1)) / 2 ∈ Icc (τ p) (τ (p + 1)) := by
      constructor <;> linarith [hτ p hp]
    have h := oneJump_tangent_sub_div_two_pow_le hf hD hf' hD₂ hc hL hm k (N := 2 * N)
      (j := 2 * j) (τ := subdividedTime τ fun p => (τ p + τ (p + 1)) / 2)
      (ζ := fun P => ζ (P / 2)) (fun P hP => subdividedTime_le_succ hmid hP)
      ((subdividedTime_two_mul τ _ 0).trans h0) (by omega) (fun P hP => hζ _ (by omega))
    have hw (P : ℕ) : (if P < 2 * j then 0 else 1 : ℝ) = if P / 2 < j then 0 else 1 :=
      ite_cond_congr (propext (by omega))
    have hmono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) := time_le_time hτ hab hb
    have hmem (p : ℕ) (hp : p ≤ N) : τ p ∈ Icc 0 (τ N) :=
      ⟨h0 ▸ hmono p.zero_le hp, hmono hp le_rfl⟩
    simp only [hw] at h
    rw [parisiRecursion_subdividedTime hf.continuous.measurable hmO hmid ζ,
      parisiRecursion_subdividedTime hf.continuous.measurable hmO hmid
        fun p => if p < j then 0 else 1, subdividedTime_two_mul, subdividedTime_two_mul,
      sum_mul_integral_subdividedTime hmid (fun p hp => intervalIntegrable_oneJumpSecondMoment hf
        hD hf' hD₂ hL (hmem j hj) (hmem p hp.le) (hmem _ hp))
        fun p => (ζ p - if p < j then 0 else 1) / 2, sum_range_two_mul] at h
    simp only [subdividedTime_two_mul, subdividedTime_two_mul_add_one,
      subdividedTime_two_mul_add_two] at h
    refine (sub_right_inj.2 ?_).trans_le h
    rw [pow_succ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    field_simp
    ring

/-- The recursion with the weights `0` before the time `τ j` and `1` after it has two levels. -/
private theorem parisiRecursion_one_jump_eq (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hτ : ∀ p < N, τ p ≤ τ (p + 1)) (h0 : τ 0 = 0) (hj : j ≤ N) :
    parisiRecursion f N (fun p => if p < j then 0 else 1) (fun p => √(τ (p + 1) - τ p)) =
      parisiRecursion f 2 (fun p => if p < 1 then 0 else 1)
        fun p => √(if p = 0 then τ j else τ N - τ j) := by
  have h1 := sum_range_sq_sqrt_sub hτ 0 j (by omega)
  have h2 := time_le_time hτ j.zero_le hj
  have h3 := time_le_time hτ hj le_rfl
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hj
  refine parisiRecursion_eq_of_two_blocks (a' := 1) (b' := 1) (u := 0) (v := 1) hf hO
    (fun p hp => ite_eq_left hp) (fun p hp => ite_eq_left hp)
    (fun p _ => ite_eq_right (by omega)) (fun p _ => ite_eq_right (by omega)) ?_ ?_
  · simp only [zero_add, h0, sub_zero] at h1 h2
    simp [h1, Real.sq_sqrt h2]
  · simp [sum_range_sq_sqrt_sub hτ j b le_rfl, Real.sq_sqrt (sub_nonneg.2 h3)]

/-- The inequality of the tangent for positive weights, if the jump is at the start of a level. -/
private theorem oneJump_tangent_le_of_jump_at_level (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hc : ConvexOn ℝ univ f)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (hτ : ∀ p < N, τ p ≤ τ (p + 1)) (h0 : τ 0 = 0) (hj : j ≤ N) {m : ℝ} (hm : 0 < m)
    (hζ : ∀ p < N, ζ p ∈ Icc m 1) :
    parisiRecursion f 2 (fun p => if p < 1 then 0 else 1)
          (fun p => √(if p = 0 then τ j else τ N - τ j)) 0 +
        (∑ p ∈ Finset.range N, ζ p * (∫ t in τ p..τ (p + 1), oneJumpSecondMoment f (τ N) (τ j) t) -
          ∫ t in τ j..τ N, oneJumpSecondMoment f (τ N) (τ j) t) / 2 ≤
      parisiRecursion f N ζ (fun p => √(τ (p + 1) - τ p)) 0 := by
  have hmono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) := time_le_time hτ hab hb
  have hmem (p : ℕ) (hp : p ≤ N) : τ p ∈ Icc 0 (τ N) :=
    ⟨h0 ▸ hmono p.zero_le hp, hmono hp le_rfl⟩
  have hlim : Tendsto (fun k : ℕ => parisiRecursion f N (fun p => if p < j then 0 else 1)
      (fun p => √(τ (p + 1) - τ p)) 0 + ∑ p ∈ Finset.range N, (ζ p - if p < j then 0 else 1) / 2 *
        (∫ t in τ p..τ (p + 1), oneJumpSecondMoment f (τ N) (τ j) t) -
      L ^ 2 * (1 / 2 + 1 / (2 * m)) / 2 ^ k * ∑ p ∈ Finset.range N, (τ (p + 1) - τ p) ^ 2) atTop
      (𝓝 (parisiRecursion f N (fun p => if p < j then 0 else 1)
        (fun p => √(τ (p + 1) - τ p)) 0 + ∑ p ∈ Finset.range N,
          (ζ p - if p < j then 0 else 1) / 2 *
            (∫ t in τ p..τ (p + 1), oneJumpSecondMoment f (τ N) (τ j) t) - 0)) := by
    refine tendsto_const_nhds.sub ?_
    simpa using ((tendsto_const_nhds (x := L ^ 2 * (1 / 2 + 1 / (2 * m)))).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).mul_const
        (∑ p ∈ Finset.range N, (τ (p + 1) - τ p) ^ 2)
  have h := le_of_tendsto' hlim fun k =>
    oneJump_tangent_sub_div_two_pow_le hf hD hf' hD₂ hc hL hm k hτ h0 hj hζ
  rw [parisiRecursion_one_jump_eq hf.continuous.measurable
    (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs hτ h0 hj, sub_zero] at h
  refine le_of_eq_of_le (add_right_inj _ |>.2 ?_) h
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico hj fun p hp =>
    intervalIntegrable_oneJumpSecondMoment hf hD hf' hD₂ hL (hmem j hj) (hmem p hp.2.le)
      (hmem _ hp.2), Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ j.zero_le hj,
    ← Finset.sum_Ico_consecutive _ j.zero_le hj, add_sub_assoc, ← Finset.sum_sub_distrib,
    add_div, Finset.sum_div, Finset.sum_div]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p hp => ?_)
    (Finset.sum_congr rfl fun p hp => ?_)
  · rw [ite_eq_left (Finset.mem_Ico.1 hp).2]
    ring
  · rw [ite_eq_right (Finset.mem_Ico.1 hp).1.not_gt]
    ring

/-- The inequality of the tangent for positive weights and an arbitrary time of the jump. -/
private theorem oneJump_tangent_le_of_pos (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hc : ConvexOn ℝ univ f)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (hτ : ∀ p < N + 1, τ p ≤ τ (p + 1)) (h0 : τ 0 = 0) (hcT : c ∈ Icc 0 (τ (N + 1)))
    (hζ : ∀ p < N + 1, ζ p ∈ Ioc 0 1) :
    parisiRecursion f 2 (fun p => if p < 1 then 0 else 1)
          (fun p => √(if p = 0 then c else τ (N + 1) - c)) 0 +
        (∑ p ∈ Finset.range (N + 1),
            ζ p * (∫ t in τ p..τ (p + 1), oneJumpSecondMoment f (τ (N + 1)) c t) -
          ∫ t in c..τ (N + 1), oneJumpSecondMoment f (τ (N + 1)) c t) / 2 ≤
      parisiRecursion f (N + 1) ζ (fun p => √(τ (p + 1) - τ p)) 0 := by
  obtain ⟨i, hi, hci⟩ : ∃ i < N + 1, c ∈ Icc (τ i) (τ (i + 1)) := by
    have hex : ∃ i, c ≤ τ (i + 1) := ⟨N, hcT.2⟩
    have hle := Nat.find_min' hex hcT.2
    refine ⟨Nat.find hex, by omega, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, h0]
      exact hcT.1
    · have := Nat.find_min hex (Nat.sub_lt h one_pos)
      rw [Nat.sub_add_cancel (show 1 ≤ Nat.find hex from h)] at this
      exact (not_le.1 this).le
  obtain ⟨m, hm, hmin⟩ := (Finset.range (N + 1)).exists_min_image ζ ⟨0, by simp⟩
  have hσ (p : ℕ) (hp : p < N + 1) :
      max (τ p) (min c (τ (p + 1))) ∈ Icc (τ p) (τ (p + 1)) :=
    ⟨le_max_left _ _, max_le (hτ p hp) (min_le_right _ _)⟩
  have hci' : max (τ i) (min c (τ (i + 1))) = c := by
    rw [min_eq_left hci.2, max_eq_right hci.1]
  have hmono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N + 1) := time_le_time hτ hab hb
  have hmem (p : ℕ) (hp : p ≤ N + 1) : τ p ∈ Icc 0 (τ (N + 1)) :=
    ⟨h0 ▸ hmono p.zero_le hp, hmono hp le_rfl⟩
  have h := oneJump_tangent_le_of_jump_at_level hf hD hf' hD₂ hc hL (N := 2 * (N + 1))
    (j := 2 * i + 1) (τ := subdividedTime τ fun p => max (τ p) (min c (τ (p + 1))))
    (ζ := fun P => ζ (P / 2)) (fun P hP => subdividedTime_le_succ hσ hP)
    ((subdividedTime_two_mul τ _ 0).trans h0) (by omega)
    (hζ m (Finset.mem_range.1 hm)).1 fun P hP =>
      ⟨hmin _ (Finset.mem_range.2 (by omega)), (hζ _ (by omega)).2⟩
  rwa [parisiRecursion_subdividedTime hf.continuous.measurable
    (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs hσ ζ, subdividedTime_two_mul,
    subdividedTime_two_mul_add_one, hci', sum_mul_integral_subdividedTime hσ fun p hp =>
      intervalIntegrable_oneJumpSecondMoment hf hD hf' hD₂ hL hcT (hmem p hp.le) (hmem _ hp)] at h

/-- **The tangent of the Parisi recursion at the weights with one jump.** Let `f` be convex, and let
the recursion have the weight `ζ p ∈ [0, 1]` on the time interval `[τ p, τ (p + 1)]`, where only
`ζ 0` can be `0`. Let `T = τ (N + 1)` be the total variance and let `g` be the second moment of the
derivative for the weights with the jump at `c`. Then the recursion with the weights `ζ` is at least
the recursion with the jump at `c` plus half of `∑ p, ζ p ∫ g - ∫ g over [c, T]`. -/
theorem oneJump_tangent_le_parisiRecursion (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hc : ConvexOn ℝ univ f)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (hτ : ∀ p < N + 1, τ p ≤ τ (p + 1)) (h0 : τ 0 = 0) (hcT : c ∈ Icc 0 (τ (N + 1)))
    (hζ0 : ζ 0 ∈ Icc 0 1) (hζ : ∀ p < N, ζ (p + 1) ∈ Ioc 0 1) :
    parisiRecursion f 2 (fun p => if p < 1 then 0 else 1)
          (fun p => √(if p = 0 then c else τ (N + 1) - c)) 0 +
        (∑ p ∈ Finset.range (N + 1),
            ζ p * (∫ t in τ p..τ (p + 1), oneJumpSecondMoment f (τ (N + 1)) c t) -
          ∫ t in c..τ (N + 1), oneJumpSecondMoment f (τ (N + 1)) c t) / 2 ≤
      parisiRecursion f (N + 1) ζ (fun p => √(τ (p + 1) - τ p)) 0 := by
  rcases hζ0.1.eq_or_lt with h00 | h00
  swap
  · exact oneJump_tangent_le_of_pos hf hD hf' hD₂ hc hL hτ h0 hcT fun p hp => by
      rcases p with _ | p
      exacts [⟨h00, hζ0.2⟩, hζ p (by omega)]
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 1 := Ioc_mem_nhdsGT one_pos
  have h (ε : ℝ) (hε : ε ∈ Ioc 0 1) := oneJump_tangent_le_of_pos hf hD hf' hD₂ hc hL hτ h0 hcT
    (ζ := fun p => if p = 0 then ε else ζ p) fun p hp => by
      rcases p with _ | p
      exacts [hε, hζ p (by omega)]
  simp only [Finset.sum_range_succ', parisiRecursion_succ _ N, ite_true, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, ite_false] at h ⊢
  refine le_of_tendsto_of_tendsto ?_ ?_ (hev.mono h)
  · refine tendsto_const_nhds.add (((tendsto_const_nhds.add (Tendsto.mul_const _ ?_)).sub
      tendsto_const_nhds).div_const 2)
    rw [← h00]
    exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  · have huniv : integrableExpSet (fun y => parisiRecursion f N (fun p => ζ (p + 1))
        (fun p => √(τ (p + 1 + 1) - τ (p + 1))) (0 + √(τ (0 + 1) - τ 0) * y))
          (gaussianReal 0 1) = univ := eq_univ_of_forall fun t =>
      integrable_exp_mul_comp_gaussianReal_of_isBigO (measurable_parisiRecursion hm _ _ _)
        (isBigO_parisiRecursion hm hO _ _ _) t 0 _
    have hcont := continuousOn_logMeanExp (μ := gaussianReal 0 1) fun y =>
      parisiRecursion f N (fun p => ζ (p + 1)) (fun p => √(τ (p + 1 + 1) - τ (p + 1)))
        (0 + √(τ (0 + 1) - τ 0) * y)
    rw [huniv, interior_univ] at hcont
    exact tendsto_nhdsWithin_of_tendsto_nhds
      ((continuousOn_univ.1 hcont).tendsto' _ _ (by rw [← h00]))

end SpinGlasses
