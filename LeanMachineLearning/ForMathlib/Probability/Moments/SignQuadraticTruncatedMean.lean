/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.UniformOn
public import LeanMachineLearning.ForMathlib.Probability.Moments.BoundedCoordinateRows
public import LeanMachineLearning.ForMathlib.Probability.Moments.PaleyZygmund
public import LeanMachineLearning.ForMathlib.Probability.Moments.SignCubeChaos

/-!
# The truncated mean of a squared quadratic form of a uniform sign row

Talagrand, Lemma 4.3.12. Let `ε` be a uniform sign row in `{±1}^κ`, `z ∈ ℝ^κ` and `c ∈ ℝ`. Then
`U = ⟪ε, z⟫² - c` is a degree two sign polynomial, so `𝔼 U⁴ ≤ 81 (𝔼 U²)²` by the Bonami bound
`sqrt_expect_pow_four_sum_walsh_le`, and the Paley--Zygmund inequality gives
`𝔼 min d ((⟪ε, z⟫² - c)²) ≥ (1 / 648) min d ((‖z‖² - c)² + ‖z‖⁴ - ∑ zₖ⁴)`.
Note `‖z‖⁴ - ∑ zₖ⁴ = ∑_{k ≠ l} zₖ² zₗ²`.
-/

@[expose] public section

open MeasureTheory Finset

open scoped RealInnerProductSpace

namespace ProbabilityTheory

/-- **Square of a sum.** `(∑ xₖ)² = ∑ xₖ² + 2 ∑_{|S| = 2} ∏_{k ∈ S} xₖ`, in any commutative
semiring. -/
theorem sq_sum_eq_sum_sq_add_two_mul_sum_powersetCard_two {ι R : Type*} [CommSemiring R]
    (s : Finset ι) (x : ι → R) :
    (∑ k ∈ s, x k) ^ 2 = ∑ k ∈ s, x k ^ 2 + 2 * ∑ S ∈ powersetCard 2 s, ∏ k ∈ S, x k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [powersetCard_eq_empty.2 (by simp : (∅ : Finset ι).card < 2)]
  | insert a s ha ih =>
    have hdisj : Disjoint (powersetCard 2 s) ((powersetCard 1 s).image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS hS'
      obtain ⟨T, hT, rfl⟩ := mem_image.1 hS'
      exact ha ((mem_powersetCard.1 hS).1 (mem_insert_self a T))
    have himg : ∑ S ∈ (powersetCard 1 s).image (insert a), ∏ k ∈ S, x k =
        x a * ∑ k ∈ s, x k := by
      rw [sum_image, powersetCard_one, sum_map, Finset.mul_sum]
      · refine sum_congr rfl fun k hk => ?_
        have hak : a ≠ k := fun h => ha (h ▸ hk)
        simp [prod_insert, hak]
      · intro S hS T hT hST
        have haS : a ∉ S := fun h => ha ((mem_powersetCard.1 hS).1 h)
        have haT : a ∉ T := fun h => ha ((mem_powersetCard.1 hT).1 h)
        simpa [erase_insert haS, erase_insert haT] using congrArg (fun U => U.erase a) hST
    rw [show (2 : ℕ) = 1 + 1 from rfl, powersetCard_succ_insert ha, sum_union hdisj, himg,
      sum_insert ha, sum_insert ha]
    rw [show (1 + 1 : ℕ) = 2 from rfl] at *
    rw [add_sq, ih]
    ring

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Integration against the uniform product measure on `{±1}^κ` is the finite average, for
functions valued in any `RCLike` field. -/
theorem integral_pi_uniformOn_units_eq_expect {𝕜 : Type*} [RCLike 𝕜] (f : (κ → ℤˣ) → 𝕜) :
    ∫ u, f u ∂(Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)) = univ.expect f := by
  rw [integral_pi_uniformOn_univ, Fintype.expect_eq_sum_div_card, RCLike.real_smul_eq_coe_mul]
  push_cast
  rw [inv_mul_eq_div]

omit [DecidableEq κ] in
/-- **Orthogonality of uniform signs.** For uniform signs `u` and vectors `v_k` in a real inner
product space, `E ‖∑_{k ∈ s} u_k v_k‖² = ∑_{k ∈ s} ‖v_k‖²`. -/
theorem integral_pi_uniformOn_units_norm_sum_smul_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset κ) (v : κ → E) :
    ∫ u, ‖∑ k ∈ s, ((u k : ℤ) : ℝ) • v k‖ ^ 2
        ∂(Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)) = ∑ k ∈ s, ‖v k‖ ^ 2 := by
  classical
  have hu : ∀ u : κ → ℤˣ, ‖∑ k ∈ s, ((u k : ℤ) : ℝ) • v k‖ ^ 2 =
      ∑ k ∈ s, ∑ l ∈ s, ⟪v k, v l⟫ * (walsh {k} u * walsh {l} u) := fun u => by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun k _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [real_inner_smul_left, real_inner_smul_right, walsh, prod_singleton]
    ring
  simp_rw [integral_pi_uniformOn_units_eq_expect, hu, Finset.expect_sum_comm, ← mul_expect,
    expect_walsh_mul_walsh, singleton_inj, mul_ite, mul_one, mul_zero, sum_ite_eq]
  exact sum_congr rfl fun k hk => by simp only [hk, ↓reduceIte, real_inner_self_eq_norm_sq]

/-- Coefficients of the sign polynomial `⟪u, z⟫² - c`: the constant `a = ‖z‖² - c` at `∅`, and
`2 ∏_{k ∈ S} zₖ` at the pairs `S`. -/
private def quadCoeff (z : κ → ℝ) (a : ℝ) (S : Finset κ) : ℝ :=
  if S = ∅ then a else if S.card = 2 then 2 * ∏ k ∈ S, z k else 0

omit [Fintype κ] in
private theorem quadCoeff_eq_zero {z : κ → ℝ} {a : ℝ} {S : Finset κ} (h0 : S ≠ ∅)
    (h2 : S.card ≠ 2) : quadCoeff z a S = 0 := by
  simp [quadCoeff, h0, h2]

omit [Fintype κ] in
private theorem quadCoeff_of_card_two {z : κ → ℝ} {a : ℝ} {S : Finset κ} (h2 : S.card = 2) :
    quadCoeff z a S = 2 * ∏ k ∈ S, z k := by
  have h0 : S ≠ ∅ := fun h => by simp [h] at h2
  simp [quadCoeff, h0, h2]

omit [DecidableEq κ] in
/-- A sum over the subsets of `κ` of a function supported on `∅` and the pairs. -/
private theorem sum_powerset_univ_eq {f : Finset κ → ℝ}
    (hf : ∀ S, S ≠ ∅ → S.card ≠ 2 → f S = 0) :
    ∑ S ∈ univ.powerset, f S = f ∅ + ∑ S ∈ powersetCard 2 univ, f S := by
  classical
  have hsub : insert (∅ : Finset κ) (powersetCard 2 (univ : Finset κ)) ⊆ univ.powerset := fun S _ =>
    mem_powerset.2 (subset_univ _)
  have hnot : (∅ : Finset κ) ∉ powersetCard 2 (univ : Finset κ) := by simp [mem_powersetCard]
  rw [← sum_subset hsub, sum_insert hnot]
  intro S _ hS
  simp only [mem_insert, mem_powersetCard, not_or, subset_univ, true_and] at hS
  exact hf S hS.1 hS.2

/-- **The sign polynomial.** `⟪u, z⟫² - c = ∑_S quadCoeff S * walsh S u`. -/
private theorem inner_sq_sub_eq_sum_walsh (z : EuclideanSpace ℝ κ) (c : ℝ) (u : κ → ℤˣ) :
    ⟪(WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) : EuclideanSpace ℝ κ), z⟫ ^ 2 - c =
      ∑ S ∈ univ.powerset, quadCoeff z (‖z‖ ^ 2 - c) S * walsh S u := by
  rw [sum_powerset_univ_eq fun S h0 h2 => by rw [quadCoeff_eq_zero h0 h2, zero_mul]]
  have hin : ⟪(WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) : EuclideanSpace ℝ κ), z⟫ =
      ∑ k, ((u k : ℤ) : ℝ) * z k := by
    simp [PiLp.inner_apply, mul_comm]
  have hsq := sq_sum_eq_sum_sq_add_two_mul_sum_powersetCard_two univ
    fun k => ((u k : ℤ) : ℝ) * z k
  have hnorm : ∑ k, (((u k : ℤ) : ℝ) * z k) ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_pow, Real.norm_eq_abs, sq_abs, sq (((u k : ℤ) : ℝ)), cast_units_mul_self, one_mul]
  have hpair : ∑ S ∈ powersetCard 2 univ, quadCoeff z (‖z‖ ^ 2 - c) S * walsh S u =
      2 * ∑ S ∈ powersetCard 2 univ, ∏ k ∈ S, ((u k : ℤ) : ℝ) * z k := by
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [quadCoeff_of_card_two (mem_powersetCard.1 hS).2, prod_mul_distrib, walsh]
    ring
  rw [hpair, hin, hsq, hnorm]
  simp only [quadCoeff, walsh, ite_true, prod_empty, mul_one]
  ring

omit [DecidableEq κ] in
/-- `2 ∑_{|S| = 2} ∏_{k ∈ S} zₖ² = ‖z‖⁴ - ∑ zₖ⁴`. -/
private theorem two_mul_sum_powersetCard_two_prod_sq (z : EuclideanSpace ℝ κ) :
    2 * ∑ S ∈ powersetCard 2 (univ : Finset κ), ∏ k ∈ S, z k ^ 2 = ‖z‖ ^ 4 - ∑ k, z k ^ 4 := by
  have h := sq_sum_eq_sum_sq_add_two_mul_sum_powersetCard_two univ fun k => z k ^ 2
  have hn : ‖z‖ ^ 2 = ∑ k, z k ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, hn, h]
  simp only [← pow_mul]
  ring

/-- The weighted sum of squares of the coefficients of the sign polynomial `⟪u, z⟫² - c`. -/
private theorem sum_powerset_mul_quadCoeff_sq (z : EuclideanSpace ℝ κ) (a : ℝ) (w : ℕ → ℝ) :
    ∑ S ∈ univ.powerset, w S.card * quadCoeff z a S ^ 2 =
      w 0 * a ^ 2 + w 2 * (4 * ∑ S ∈ powersetCard 2 (univ : Finset κ), ∏ k ∈ S, z k ^ 2) := by
  rw [sum_powerset_univ_eq fun S h0 h2 => by rw [quadCoeff_eq_zero h0 h2]; simp]
  have h0 : quadCoeff z a ∅ = a := by simp [quadCoeff]
  have hS : ∀ S ∈ powersetCard 2 (univ : Finset κ),
      w S.card * quadCoeff z a S ^ 2 = w 2 * (4 * ∏ k ∈ S, z k ^ 2) := fun S hS => by
    have h2 := (mem_powersetCard.1 hS).2
    rw [quadCoeff_of_card_two h2, h2, mul_pow, prod_pow]
    ring
  rw [h0, card_empty, sum_congr rfl hS, ← mul_sum, ← mul_sum]

/-- The second moment of `⟪u, z⟫² - c` over uniform signs. -/
private theorem expect_inner_sq_sub_sq (z : EuclideanSpace ℝ κ) (c : ℝ) :
    univ.expect (fun u : κ → ℤˣ => (⟪(WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) :
      EuclideanSpace ℝ κ), z⟫ ^ 2 - c) ^ 2) =
      (‖z‖ ^ 2 - c) ^ 2 + 2 * (‖z‖ ^ 4 - ∑ k, z k ^ 4) := by
  simp_rw [inner_sq_sub_eq_sum_walsh]
  rw [expect_sq_sum_walsh]
  have := sum_powerset_mul_quadCoeff_sq z (‖z‖ ^ 2 - c) fun _ => 1
  simp only [one_mul] at this
  rw [this, ← two_mul_sum_powersetCard_two_prod_sq]
  ring

/-- **Hypercontractivity for `⟪u, z⟫² - c`:** `𝔼 P⁴ ≤ 81 (𝔼 P²)²`. -/
private theorem expect_inner_sq_sub_pow_four_le (z : EuclideanSpace ℝ κ) (c : ℝ) :
    univ.expect (fun u : κ → ℤˣ => (⟪(WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) :
      EuclideanSpace ℝ κ), z⟫ ^ 2 - c) ^ 4) ≤
      81 * (univ.expect fun u : κ → ℤˣ => (⟪(WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) :
        EuclideanSpace ℝ κ), z⟫ ^ 2 - c) ^ 2) ^ 2 := by
  rw [expect_inner_sq_sub_sq]
  have hb := sqrt_expect_pow_four_sum_walsh_le (univ : Finset κ) (quadCoeff z (‖z‖ ^ 2 - c))
  simp_rw [← inner_sq_sub_eq_sum_walsh] at hb
  have hw := sum_powerset_mul_quadCoeff_sq z (‖z‖ ^ 2 - c) fun n => 3 ^ n
  rw [hw] at hb
  have he : 0 ≤ ∑ S ∈ powersetCard 2 (univ : Finset κ), ∏ k ∈ S, z k ^ 2 :=
    sum_nonneg fun S _ => prod_nonneg fun k _ => sq_nonneg _
  have h4 : 0 ≤ univ.expect (fun u : κ → ℤˣ => (⟪(WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) :
      EuclideanSpace ℝ κ), z⟫ ^ 2 - c) ^ 4) :=
    Finset.expect_nonneg fun u _ => by positivity
  rw [← two_mul_sum_powersetCard_two_prod_sq]
  have hsq := Real.sq_sqrt h4
  nlinarith [Real.sqrt_nonneg (univ.expect (fun u : κ → ℤˣ => (⟪(WithLp.toLp 2 fun k =>
    ((u k : ℤ) : ℝ) : EuclideanSpace ℝ κ), z⟫ ^ 2 - c) ^ 4)), sq_nonneg (‖z‖ ^ 2 - c)]

omit [DecidableEq κ] in
/-- **Talagrand, Lemma 4.3.12.** For a uniform sign row `u ∈ {±1}^κ`, `z ∈ ℝ^κ`, `c ∈ ℝ` and
`d ≥ 0`, `𝔼 min d ((⟪u, z⟫² - c)²) ≥ (1 / 648) min d ((‖z‖² - c)² + ‖z‖⁴ - ∑ zₖ⁴)`. -/
theorem min_div_le_integral_min_inner_sq_sub_sq {d : ℝ} (hd : 0 ≤ d) (z : EuclideanSpace ℝ κ)
    (c : ℝ) :
    min d ((‖z‖ ^ 2 - c) ^ 2 + (‖z‖ ^ 4 - ∑ k, z k ^ 4)) / 648 ≤
      ∫ u : κ → ℤˣ, min d ((⟪(WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) :
        EuclideanSpace ℝ κ), z⟫ ^ 2 - c) ^ 2)
        ∂(Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)) := by
  classical
  set μ : Measure (κ → ℤˣ) := Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ) with hμ
  set X : (κ → ℤˣ) → ℝ := fun u => (⟪(WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) :
    EuclideanSpace ℝ κ), z⟫ ^ 2 - c) ^ 2 with hX
  have h2 : ∫ u, X u ∂μ = (‖z‖ ^ 2 - c) ^ 2 + 2 * (‖z‖ ^ 4 - ∑ k, z k ^ 4) := by
    rw [hμ, integral_pi_uniformOn_units_eq_expect]
    exact expect_inner_sq_sub_sq z c
  have h4 : ∫ u, X u ^ 2 ∂μ ≤ 81 * (∫ u, X u ∂μ) ^ 2 := by
    rw [hμ, integral_pi_uniformOn_units_eq_expect, integral_pi_uniformOn_units_eq_expect]
    simpa only [hX, ← pow_mul] using expect_inner_sq_sub_pow_four_le z c
  have hpz := min_div_le_integral_min_of_integral_sq_le (P := μ) (X := X)
    (measurable_of_finite _) (fun u => sq_nonneg _) MemLp.of_discrete hd (by norm_num) h4
  have hb : 0 ≤ ‖z‖ ^ 4 - ∑ k, z k ^ 4 := by
    rw [← two_mul_sum_powersetCard_two_prod_sq]
    exact mul_nonneg two_pos.le (sum_nonneg fun S _ => prod_nonneg fun k _ => sq_nonneg _)
  refine le_trans ?_ hpz
  rw [h2]
  set a := (‖z‖ ^ 2 - c) ^ 2
  set b := ‖z‖ ^ 4 - ∑ k, z k ^ 4
  have h1 : min d (a + b) / 2 ≤ min d ((a + 2 * b) / 2) :=
    le_min (by linarith [min_le_left d (a + b)]) (by linarith [min_le_right d (a + b)])
  calc min d (a + b) / 648 = (min d (a + b) / 2) / (4 * 81) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h1 (by norm_num)

end ProbabilityTheory
