/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanLeTail
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.Localization

/-!
# The smoothed Gibbs mass of a region around a signed center

Talagrand, Section 4.3, proof of Theorem 4.3.2, (4.109)--(4.115). Write `N = |ι|`, `M = |κ|`
and `u = N ρ² m²`.

* `SpinGlasses.exists_const_measureReal_smoothedGibbs_le_exp_of_region`: for fixed rows of
  constant squared norm `dim E`, a center `c` with `∑ i, ⟪η i, c⟫² ≤ N ‖c‖²` and a measurable set
  `A ⊆ closedBall c ρ`, the load `dim E ≤ u / L²`, the operator bound `‖∑ (η i ⊗ η i - id)‖ ≤
  N ρ m / L²` and the penalty bound `∑ min 1 ((⟪η i, z⟫² - m²)²) ≥ u / L` on `A` give
  `Ḡ A ≤ exp (-u / (4096 L))`. All numerical bookkeeping of (4.110)--(4.115) is in this lemma.

The rows are `S (η i)`, where `S = axisScaling e s` fixes the pivot direction `e` and multiplies its
orthogonal complement by `s ∈ [0, 1]`; the conditions are on `S z` for `z ∈ A`. The bounds have the
additional factor `√(s² + (1 - s²) / a)`, `a = 1 - β (1 - m²)`, which is `1` for `s = 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module Set
open scoped RealInnerProductSpace

universe u v w

namespace SpinGlasses

/-- **The deterministic region estimate (4.110)--(4.115).** There is a universal `L ≥ 2 ^ 34` such
that the following holds. Let `η` be rows of constant squared norm `dim E` in a finite-dimensional
inner product space `E`, with a unit vector `e` with `⟪η i, e⟫ = 1`, let `β ≥ 1`, `h ≥ 0` and
`m = tanh (β m + h) > 0`. Let `c` be a center with `‖c‖ + ρ ≤ 2 m` and `∑ i, ⟪η i, c⟫² ≤ N ‖c‖²`
(for `c = t eₖ` with sign rows this is an equality). Let `0 ≤ s ≤ 1`, `S = axisScaling e s`, and let
`A` be a measurable set with `S z ∈ closedBall c ρ` for `z ∈ A`. If `dim E ≤ N ρ² m² / L²`, the
operator norm of `∑ i, (η i ⊗ η i - id)` is at most `N ρ m / L²`, and the truncated penalty at `S z`
is at least `N ρ² m² / L` for `z ∈ A`, then the smoothed Gibbs measure for the rows `S (η i)`
satisfies `Ḡ A ≤ √(s² + (1 - s²) / a) exp (-(N ρ² m² / (4096 L)))`, `a = 1 - β (1 - m²)`. -/
theorem exists_const_measureReal_smoothedGibbs_le_exp_of_region :
    ∃ L : ℝ, 2 ^ 34 ≤ L ∧ ∀ {ι : Type u} {E : Type v} [Fintype ι]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (η : ι → E) {β : ℝ}, 1 ≤ β → 0 < Fintype.card ι →
      ∀ {h m : ℝ}, 0 ≤ h → 0 < m → ∀ {e : E}, ‖e‖ = 1 → (∀ i, ⟪η i, e⟫ = 1) →
      Real.tanh (β * m + h) = m → (∀ i, ‖η i‖ ^ 2 = finrank ℝ E) →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ∀ {c : E} {ρ : ℝ} {A : Set E}, MeasurableSet A →
      (∀ z ∈ A, axisScaling e s z ∈ Metric.closedBall c ρ) → 0 < ρ →
      ‖c‖ + ρ ≤ 2 * m → ∑ i, ⟪η i, c⟫ ^ 2 ≤ Fintype.card ι * ‖c‖ ^ 2 →
      (finrank ℝ E : ℝ) ≤ Fintype.card ι * ρ ^ 2 * m ^ 2 / L ^ 2 →
      ‖∑ i, ((innerSL ℝ (η i)).smulRight (η i) - ContinuousLinearMap.id ℝ E)‖ ≤
        Fintype.card ι * ρ * m / L ^ 2 →
      (∀ z ∈ A, Fintype.card ι * ρ ^ 2 * m ^ 2 / L ≤
        ∑ i, min 1 ((⟪η i, axisScaling e s z⟫ ^ 2 - m ^ 2) ^ 2)) →
      (hopfieldSmoothedGibbs β (fun _ => h) fun i => axisScaling e s (η i)).real A ≤
        √(s ^ 2 + (1 - s ^ 2) / (1 - β * (1 - m ^ 2))) * Real.exp (-(Fintype.card ι * ρ ^ 2 * m ^ 2
            / (4096 * L))) := by
  obtain ⟨Lg, hLg0, hLg⟩ := exists_const_measureReal_axisScaling_le_of_opNorm_le.{u, v}
  set L : ℝ := 2 ^ 34 * (1 + Lg) with hL
  have hL34 : (2 : ℝ) ^ 34 ≤ L := by
    rw [hL]; exact le_mul_of_one_le_right (by positivity) (by linarith)
  refine ⟨L, hL34, ?_⟩
  intro ι E _ _ _ _ _ _ η β hβ hN h m hh hm e he hηe hroot hnorm s hs0 hs1 c ρ A hA hAB hρ hcρ hc
      hload
    hop hTz
  clear_value L
  have hβ0 : 0 < β := by linarith
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set d₀ : ℝ := (finrank ℝ E : ℝ) with hd₀
  set a : ℝ := 1 - β * (1 - m ^ 2) with ha
  have hL0 : 0 < L := by linarith
  have hL2048 : (2048 : ℝ) ≤ L := le_trans (by norm_num) hL34
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have ha23 : 2 / 3 * m ^ 2 ≤ a :=
    Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ0 hh hm hroot
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha23
  have ha1 : a ≤ m ^ 2 := by
    have hm2 : m ^ 2 ≤ 1 := pow_le_one₀ hm.le hm1.le
    have := mul_nonneg (sub_nonneg.2 hβ) (sub_nonneg.2 hm2)
    rw [ha]; linarith
  obtain ⟨hrow2, hrow4⟩ := row_norm_conditions_of_norm_sq_eq_finrank η hnorm
  set u : ℝ := N * ρ ^ 2 * m ^ 2 with hu
  have hu0 : 0 < u := by positivity
  have hρ2 : ρ ≤ 2 * m := by have := norm_nonneg c; linarith
  have hd₀0 : 0 ≤ d₀ := Nat.cast_nonneg _
  have hα : d₀ ≤ N * m ^ 4 := by
    refine hload.trans ?_
    have h1 : N * ρ ^ 2 * m ^ 2 ≤ N * (2 * m) ^ 2 * m ^ 2 := by gcongr
    have h2 : u / L ^ 2 ≤ u / 4 := div_le_div_of_nonneg_left hu0.le (by norm_num)
      (by calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2)
    linarith
  set T : ℝ := u / L with hT
  have hT0 : 0 < T := by positivity
  have hθ : N * ρ * m / L ^ 2 * (2 * ‖c‖ * ρ + ρ ^ 2) ≤ T / 512 := by
    have h1 : 2 * ‖c‖ * ρ + ρ ^ 2 ≤ 4 * m * ρ := by
      linarith [mul_le_mul_of_nonneg_left hcρ hρ.le, sq_nonneg ρ]
    have h2 : N * ρ * m / L ^ 2 * (2 * ‖c‖ * ρ + ρ ^ 2) ≤ N * ρ * m / L ^ 2 * (4 * m * ρ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h2.trans ?_
    have h3 : N * ρ * m / L ^ 2 * (4 * m * ρ) = 4 * u / L ^ 2 := by rw [hu]; ring
    rw [h3, hT, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_nonneg (mul_pos hu0 hL0).le (sub_nonneg.2 hL2048)]
  have hTa : T ≤ 1024 * a * N * ρ ^ 2 := by
    have h1 : u ≤ N * ρ ^ 2 * (3 / 2 * a) := by rw [hu]; gcongr; linarith
    have h2 : T ≤ u := div_le_self hu0.le (by linarith)
    linarith [(by positivity : 0 ≤ N * ρ ^ 2 * a)]
  have hmain := hLg η hβ hN hh hm he hηe hroot hrow2 hrow4 hα hs0 hs1 hA hTa hAB hρ hT0 hc hop
    hθ hTz
  rw [← hd₀, ← ha] at hmain
  refine hmain.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  -- the base is at most `B = Lg L`, the exponent absorbs it
  set B : ℝ := Lg * L with hB
  have hB0 : 0 < B := by positivity
  clear_value B
  have hbase : Lg * a * N * ρ ^ 2 / T ≤ B := by
    have : Lg * a * N * ρ ^ 2 / T = Lg * L * (a / m ^ 2) := by
      rw [hT, hu]; field_simp
    rw [this, hB]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 ha1)
  have hbase0 : 0 ≤ Lg * a * N * ρ ^ 2 / T := by positivity
  have hsqrt : Real.sqrt B ≤ L / 4096 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [hB, hL]
    have h1 : Lg * (1 + Lg) ≤ (1 + Lg) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    calc Lg * (2 ^ 34 * (1 + Lg)) = 2 ^ 34 * (Lg * (1 + Lg)) := by ring
      _ ≤ 2 ^ 34 * (1 + Lg) ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 2 ^ 44 * (1 + Lg) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ = (2 ^ 34 * (1 + Lg) / 4096) ^ 2 := by ring
  have hlog : Real.log B ≤ 2 * Real.sqrt B := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hB0)
    rw [Real.log_sqrt hB0.le] at h1
    linarith
  have hM0 : 0 ≤ d₀ := hd₀0
  calc (Lg * a * N * ρ ^ 2 / T) ^ (d₀ / 2) * Real.exp (-(β * T / 2048))
      ≤ B ^ (d₀ / 2) * Real.exp (-(β * T / 2048)) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hbase0 hbase (by positivity))
          (Real.exp_pos _).le
    _ = Real.exp (Real.log B * (d₀ / 2) + -(β * T / 2048)) := by
        rw [Real.exp_add, Real.rpow_def_of_pos hB0]
    _ ≤ Real.exp (-(N * ρ ^ 2 * m ^ 2 / (4096 * L))) := by
        refine Real.exp_le_exp.2 ?_
        have h1 : Real.log B * (d₀ / 2) ≤ Real.sqrt B * d₀ :=
          calc Real.log B * (d₀ / 2) ≤ 2 * Real.sqrt B * (d₀ / 2) :=
                mul_le_mul_of_nonneg_right hlog (by positivity)
            _ = Real.sqrt B * d₀ := by ring
        have h2 : Real.sqrt B * d₀ ≤ L / 4096 * (u / L ^ 2) :=
          mul_le_mul hsqrt hload hM0 (by positivity)
        have h3 : L / 4096 * (u / L ^ 2) = u / (4096 * L) := by field_simp
        have h4 : u / L ≤ β * T := by
          rw [hT]; exact le_mul_of_one_le_left (div_nonneg hu0.le hL0.le) hβ
        have h5 : u / (2048 * L) ≤ β * T / 2048 := by
          rw [show u / (2048 * L) = (u / L) / 2048 by field_simp]
          exact div_le_div_of_nonneg_right h4 (by norm_num)
        have h6 : u / (2048 * L) = 2 * (u / (4096 * L)) := by field_simp; ring
        linarith

/-- The scale relation `ρ ≤ 4 ξ m` turns the load unit `N ρ² m²` into the penalty rate
`N ξ² m⁴ / 3317760`, with a loss of the factor `16`. A pure statement about real numbers. -/
private theorem sq_mul_div_le_penalty_rate {N ρ m ξ : ℝ} (hN : 0 ≤ N) (hρ : 0 < ρ)
    (hρξ : ρ ≤ 4 * ξ * m) :
    N * ρ ^ 2 * m ^ 2 / (16 * 3317760) ≤ N * (ξ ^ 2 * m ^ 4) / 3317760 := by
  have h1 : ρ ^ 2 ≤ (4 * ξ * m) ^ 2 := pow_le_pow_left₀ hρ.le hρξ 2
  have h2 : N * ρ ^ 2 * m ^ 2 ≤ N * (4 * ξ * m) ^ 2 * m ^ 2 := by gcongr
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  linarith [show N * (4 * ξ * m) ^ 2 * m ^ 2 = 16 * (N * (ξ ^ 2 * m ^ 4)) by ring]

/-- The penalty threshold of Proposition 4.3.8 is at least `N ρ² m² / LD` at the load
`M ≤ N ρ² m² / (1280² LD⁴)`, `ρ ≤ 4 ξ m`, `LD ≥ 2 ^ 34`. A pure statement about real numbers. -/
private theorem penalty_threshold_ge {N M ρ m ξ LD : ℝ} (hLD : (2 : ℝ) ^ 34 ≤ LD) (hN : 0 < N)
    (hm : 0 < m) (hξ0 : 0 < ξ) (hρ : 0 < ρ) (hρξ : ρ ≤ 4 * ξ * m) (hM0 : 0 ≤ M)
    (hMu : M ≤ N * ρ ^ 2 * m ^ 2 / (1280 ^ 2 * LD ^ 4)) :
    N * ρ ^ 2 * m ^ 2 / LD ≤
      N * (ξ ^ 2 * m ^ 4) / 3317760 - M * Real.log (1 + 3317760 * ρ / (ξ * m)) := by
  have hLD1 : (1 : ℝ) ≤ LD := le_trans (by norm_num) hLD
  have hLP4 : LD ^ 4 ≥ LD := le_self_pow₀ hLD1 (by norm_num)
  have hlog17 : Real.log (1 + 3317760 * ρ / (ξ * m)) ≤ 17 := by
    have hq : ρ / (ξ * m) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h1 : 1 + 3317760 * ρ / (ξ * m) ≤ 2 ^ 24 := by
      rw [mul_div_assoc]; nlinarith
    calc Real.log (1 + 3317760 * ρ / (ξ * m)) ≤ Real.log (2 ^ 24) :=
          Real.log_le_log (by positivity) h1
      _ = 24 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 17 := by have := Real.log_two_lt_d9; linarith
  have hu0 : 0 < N * ρ ^ 2 * m ^ 2 := by positivity
  have hM17 : M * 17 ≤ N * ρ ^ 2 * m ^ 2 / (32 * 3317760) := by
    have h1 : N * ρ ^ 2 * m ^ 2 / (1280 ^ 2 * LD ^ 4) ≤
        N * ρ ^ 2 * m ^ 2 / (17 * (32 * 3317760)) :=
      div_le_div_of_nonneg_left hu0.le (by norm_num) (by linarith)
    nlinarith
  have f1 := sq_mul_div_le_penalty_rate hN.le hρ hρξ
  have f3 : N * ρ ^ 2 * m ^ 2 / LD ≤ N * ρ ^ 2 * m ^ 2 / (32 * 3317760) :=
    div_le_div_of_nonneg_left hu0.le (by norm_num) (by linarith)
  have f4 := mul_le_mul_of_nonneg_left hlog17 hM0
  linarith

/-- For sign rows, a center `t eₖ` has `⟪η i, t eₖ⟫² = t²` for every site `i`. -/
private theorem inner_sq_sign_row_smul_single {κ : Type*} [Fintype κ] [DecidableEq κ]
    (u : κ → ℤˣ) (t : ℝ) (k : κ) :
    ⟪(WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) : EuclideanSpace ℝ κ),
      t • EuclideanSpace.single k (1 : ℝ)⟫ ^ 2 = t ^ 2 := by
  have : ((u k : ℤ) : ℝ) ^ 2 = 1 := Int.units_cast_sq _
  simp only [inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  rw [mul_pow, this, mul_one]

/-- **The expected smoothed Gibbs mass of a region around a signed center, (4.109)--(4.115).**
There is a universal `L ≥ 1` such that the following holds. Let `ζ : ι × κ → Ω → ℤˣ` have
the first pattern `k₀` identically one and the other entries independent uniform signs, with
rows `η i ω = (ζ (i, k))ₖ`, `N = |ι|`, `M = |κ|`. Let `β ≥ 1`, `h ≥ 0`,
`m = tanh (β m + h) > 0`. Let `c = t eₖ` with `|t| + ρ ≤ 2 m`, `0 < ρ ≤ 4 ξ m`, `0 < ξ ≤ 1`, and
`A ⊆ closedBall c ρ` measurable, all of whose points are at distance at least `ξ m` from every
`± m eₖ'`. Let `0 ≤ s ≤ 1`, let `S` fix `e_{k₀}` and multiply the other coordinates by `s`, and let
`a = 1 - β (1 - m²)`. If `M ≤ N ρ² m² / L`, then the smoothed Gibbs measure for the rows `S (η i)`
satisfies `E Ḡ {z | S z ∈ A} ≤ (5 + √(s² + (1 - s²) / a)) exp (-N ρ² m² / L)`. The book has `s = 1`,
where the constant is `6`. The large ball (4.109) is
`t = 0`, `ρ = 2 m`, `ξ = 1 / 2`; the
annulus (4.112) around `τ m eₖ` is `t = τ m`, `ρ = 2⁻ˡ m`, `ξ m = ρ / 2`. -/
theorem exists_const_integral_measureReal_smoothedGibbs_region_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      ∀ {β h m : ℝ}, 1 ≤ β → 0 ≤ h → 0 < m → Real.tanh (β * m + h) = m →
      0 < Fintype.card ι → ∀ {ξ ρ t : ℝ} (k : κ), |t| + ρ ≤ 2 * m → 0 < ρ → 0 < ξ → ξ ≤ 1 →
      ρ ≤ 4 * ξ * m → (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ ^ 2 * m ^ 2 / L →
      ∀ {A : Set (EuclideanSpace ℝ κ)}, MeasurableSet A →
      A ⊆ Metric.closedBall (t • EuclideanSpace.single k (1 : ℝ)) ρ →
      (∀ z ∈ A, ∀ k', ξ * m ≤ ‖z - m • EuclideanSpace.single k' (1 : ℝ)‖ ∧
        ξ * m ≤ ‖z + m • EuclideanSpace.single k' (1 : ℝ)‖) →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∫ ω, (hopfieldSmoothedGibbs β (fun _ => h) scaledPatternRows[k₀, s; ζ, ω]).real
          (axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s ⁻¹' A) ∂P ≤
        (5 + √(s ^ 2 + (1 - s ^ 2) / (1 - β * (1 - m ^ 2)))) * Real.exp (-(Fintype.card ι * ρ ^ 2 *
            m ^ 2 / L)) := by
  obtain ⟨LD, hLD34, hD⟩ := exists_const_measureReal_smoothedGibbs_le_exp_of_region.{u, v}
  refine ⟨1280 ^ 2 * LD ^ 4, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ LD ^ 4 := one_le_pow₀ (le_trans (by norm_num) hLD34)
    linarith
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hpiv hind hlaw β h m hβ hh hm hroot hN ξ ρ t k hcρ hρ hξ0 hξ1 hρξ
    hload A hA hAB hAz s hs0 hs1
  have hβ0 : 0 < β := by linarith
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hLD1 : (1 : ℝ) ≤ LD := le_trans (by norm_num) hLD34
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set M : ℝ := (Fintype.card κ : ℝ) with hMdef
  set c : EuclideanSpace ℝ κ := t • EuclideanSpace.single k (1 : ℝ) with hc
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hcn : ‖c‖ = |t| := by
    rw [hc, norm_smul]; simp
  have hρ2 : ρ ≤ 2 * m := by have := abs_nonneg t; linarith
  have hr : ∀ z ∈ Metric.closedBall c ρ, ‖z‖ ≤ 2 * m := fun z hz => by
    have h1 : ‖z - c‖ ≤ ρ := by simpa [dist_eq_norm] using hz
    have h2 := norm_add_le c (z - c)
    rw [add_sub_cancel] at h2
    linarith
  -- numerical facts about the universal constant
  have hLP4 : LD ^ 4 ≥ LD := le_self_pow₀ hLD1 (by norm_num)
  have hLP0 : 0 < 1280 ^ 2 * LD ^ 4 := by positivity
  have hLD2 : LD ^ 2 ≤ 1280 ^ 2 * LD ^ 4 := by
    have h1 : LD ^ 2 ≤ LD ^ 4 := pow_le_pow_right₀ hLD1 (by norm_num)
    have : LD ^ 4 ≤ 1280 ^ 2 * LD ^ 4 := le_mul_of_one_le_left (by positivity) (by norm_num)
    linarith
  have hLD4096 : 4096 * LD ≤ 1280 ^ 2 * LD ^ 4 := by
    have : 1280 ^ 2 * LD ≤ 1280 ^ 2 * LD ^ 4 := mul_le_mul_of_nonneg_left hLP4 (by positivity)
    linarith
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = ρ * m / (1280 * LD ^ 2) := ⟨_, rfl⟩
  have ha'0 : 0 < a' := by rw [ha']; positivity
  have hρm : ρ * m ≤ 2 := by
    have h1 : ρ * m ≤ 2 * m * m := mul_le_mul_of_nonneg_right hρ2 hm.le
    have h2 : m * m ≤ 1 := by
      simpa using mul_le_mul hm1.le hm1.le hm.le zero_le_one
    linarith
  have hLD22 : (2 : ℝ) ≤ LD ^ 2 := by
    have : (2 : ℝ) ≤ LD := le_trans (by norm_num) hLD34
    nlinarith
  have ha'1 : a' ≤ 1 := by
    rw [ha', div_le_one (by positivity)]
    linarith
  have h1280 : 1280 * (N * a') = N * ρ * m / LD ^ 2 := by rw [ha']; field_simp
  have hNa : N * a' ^ 2 = N * ρ ^ 2 * m ^ 2 / (1280 ^ 2 * LD ^ 4) := by rw [ha']; field_simp
  have hload2 : M ≤ N * a' ^ 2 := by rw [hNa]; exact hload
  have hG := measureReal_opNorm_sum_rankOne_sub_id_gt_le_of_load k₀ hpiv hind hlaw ha'0 ha'1 hload2
  have hB := measureReal_gram_and_exists_penalty_lt_le k₀ hpiv hind hlaw hm hm1.le hξ0 hξ1 hρ.le c
    hr hAB hAz
  have hu0 : 0 < N * ρ ^ 2 * m ^ 2 := by positivity
  have hMu : M ≤ N * ρ ^ 2 * m ^ 2 / (1280 ^ 2 * LD ^ 4) := hload
  have hTbound := penalty_threshold_ge hLD34 hNr hm hξ0 hρ hρξ hM0 hMu
  -- the measurable mass, the two bad events and the good event
  set F : ℝ := √(s ^ 2 + (1 - s ^ 2) / (1 - β * (1 - m ^ 2))) with hF
  have hAS : MeasurableSet (axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s ⁻¹' A) :=
    hA.preimage (axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s).continuous.measurable
  have hmean := integral_measureReal_hopfieldSmoothedGibbs_le_measureReal_lt_add (P := P)
    (aemeasurable_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable)) hβ0
    hN (fun _ => h) (fun a i => axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s
      (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ)) hAS
    (δ := F * Real.exp (-(N * ρ ^ 2 * m ^ 2 / (4096 * LD)))) (by positivity)
  have hevent : P.real {ω | F * Real.exp (-(N * ρ ^ 2 * m ^ 2 / (4096 * LD))) <
      (hopfieldSmoothedGibbs β (fun _ => h) scaledPatternRows[k₀, s; ζ, ω]).real
        (axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s ⁻¹' A)} ≤
      4 * Real.exp (-(6 * (N * a' ^ 2))) + Real.exp (-(N * (ξ ^ 2 * m ^ 4) / 3317760)) := by
    refine le_trans ?_ (add_le_add hG hB)
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_union_le _ _)
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_and, not_exists] at hnot hω
    obtain ⟨hop, hlow⟩ := hnot
    set rows : ι → EuclideanSpace ℝ κ := fun i =>
      WithLp.toLp 2 fun k => (((ζ (i, k) ω : ℤˣ) : ℤ) : ℝ) with hrows
    have hNle : 1280 * (N * a') ≤ N := by
      rw [h1280, div_le_iff₀ (by positivity)]
      calc N * ρ * m = N * (ρ * m) := by ring
        _ ≤ N * LD ^ 2 := mul_le_mul_of_nonneg_left (hρm.trans hLD22) hNr.le
    have hgram := sum_sq_inner_le_two_mul_card_of_norm_sum_rankOne_sub_id_le rows
      (hop.trans hNle)
    have hlow' := hlow hgram
    obtain ⟨hnorm, -, -, hηe⟩ := sign_rows_conditions (fun i k => ζ (i, k) ω) (fun i => hpiv i ω)
      rows fun i => rfl
    have hsq : ∀ i, ⟪rows i, c⟫ ^ 2 = t ^ 2 := fun i =>
      inner_sq_sign_row_smul_single (fun k => ζ (i, k) ω) t k
    have hcsum : ∑ i, ⟪rows i, c⟫ ^ 2 ≤ N * ‖c‖ ^ 2 := by
      simp only [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcn, sq_abs]
      exact le_rfl
    have hmain := hD rows hβ hN hh hm (e := EuclideanSpace.single k₀ (1 : ℝ)) (by simp) hηe hroot
      hnorm hs0 hs1 hAS (fun z hz => hAB hz) hρ (by rw [hcn]; exact hcρ) hcsum
      (by rw [finrank_euclideanSpace]; exact hMu.trans (div_le_div_of_nonneg_left hu0.le
        (by positivity) hLD2))
      (hop.trans (le_of_eq h1280)) (fun z hz => hTbound.trans (hlow' _ hz))
    exact absurd hω (not_lt.2 hmain)
  have hfin : ∀ x : ℝ, N * ρ ^ 2 * m ^ 2 / (1280 ^ 2 * LD ^ 4) ≤ x →
      Real.exp (-x) ≤ Real.exp (-(N * ρ ^ 2 * m ^ 2 / (1280 ^ 2 * LD ^ 4))) := fun x hx =>
    Real.exp_le_exp.2 (neg_le_neg hx)
  have e1 := hfin (6 * (N * a' ^ 2)) (by
    rw [hNa]; exact le_mul_of_one_le_left (div_nonneg hu0.le hLP0.le) (by norm_num))
  have e2 := hfin (N * (ξ ^ 2 * m ^ 4) / 3317760) (by
    have f1 := sq_mul_div_le_penalty_rate hNr.le hρ hρξ
    exact le_trans (div_le_div_of_nonneg_left hu0.le (by norm_num) (by linarith)) f1)
  have e3 := hfin (N * ρ ^ 2 * m ^ 2 / (4096 * LD)) (
    div_le_div_of_nonneg_left hu0.le (by positivity) hLD4096)
  linarith [mul_le_mul_of_nonneg_left e3 (Real.sqrt_nonneg _ : 0 ≤ F)]

end SpinGlasses
