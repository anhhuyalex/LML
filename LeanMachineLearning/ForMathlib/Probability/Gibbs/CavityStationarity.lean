/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
public import LeanMachineLearning.ForMathlib.Analysis.Analytic.PowerSeriesZero
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Artanh
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfMomentsSeparating
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.PopulationFreeEntropy

/-!
# Stationary points of the Ising population free entropy solve the cavity recursion

The free entropy of the Ising model on a sparse random graph, written as a functional of the law
`Q` of the cavity magnetizations (Krzakala–Zdeborová, Section 4.3.2), has
* a site with field `h ω` and `n` neighbours of magnetizations `y i`, of partition function
  `∑ s = ±1, exp (s h ω) ∏ i, (cosh J + s y i sinh J)`;
* a link of partition function `cosh J + x x' sinh J`.

A law `Q` is a stationary point of this functional if and only if it solves the cavity recursion
("It is possible to show that the extremization leads to `Q(m)` being a solution of the cavity
recursion", Section 4.3.4).

## Main results

* `MeasureTheory.ext_of_integral_log_cosh_add_mul_sinh`: the link kernel separates laws of
  magnetizations;
* `MeasureTheory.stationary_isingPopulationFreeEntropy_iff`: stationarity is the cavity
  recursion.
-/

@[expose] public section

open Real Set Finset Function

namespace Real

/-- `n log (cosh (β / n) + a sinh (β / n)) → β a`: `n` weak links of coupling `β / n` to spins of
magnetization `a` amount to the field `β a`. -/
theorem tendsto_nat_mul_log_cosh_add_mul_sinh (β a : ℝ) :
    Filter.Tendsto (fun n : ℕ => n * log (cosh (β / n) + a * sinh (β / n))) Filter.atTop
      (nhds (β * a)) := by
  have hlin : HasDerivAt (fun x : ℝ => β * x) β 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul β
  have hd : HasDerivAt (fun x => log (cosh (β * x) + a * sinh (β * x))) (β * a) 0 := by
    have h := (hlin.cosh.add (hlin.sinh.const_mul a)).log (by simp)
    exact h.congr_deriv (by simp [mul_comm])
  have h0 : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_natCast_atTop_atTop.inv_tendsto_atTop,
      (Filter.eventually_ne_atTop 0).mono fun n hn => inv_ne_zero (Nat.cast_ne_zero.2 hn)⟩
  refine (hd.tendsto_slope_zero.comp h0).congr fun n => ?_
  simp [div_eq_mul_inv]

end Real

namespace MeasureTheory

/-- **The link kernel separates laws of magnetizations**: for `J ≠ 0`, a law on `[-1, 1]` is
determined by the function `x ↦ ∫ log (cosh J + x y sinh J)`. -/
theorem ext_of_integral_log_cosh_add_mul_sinh {J : ℝ} (hJ : J ≠ 0)
    {μ ν : Measure (Icc (-1 : ℝ) 1)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ x : Icc (-1 : ℝ) 1, ∫ y, log (cosh J + (x : ℝ) * y * sinh J) ∂μ =
      ∫ y, log (cosh J + (x : ℝ) * y * sinh J) ∂ν) : μ = ν := by
  set t := tanh J with ht
  have ht1 : |t| < 1 := abs_tanh_lt_one J
  have ht0 : t ≠ 0 := fun h0 => hJ (tanh_injective (by rw [← ht, h0, tanh_zero]))
  have habs : ∀ y : Icc (-1 : ℝ) 1, |(y : ℝ)| ≤ 1 := fun y => abs_le.2 y.2
  have hint : ∀ (κ : Measure (Icc (-1 : ℝ) 1)) [IsProbabilityMeasure κ] (n : ℕ),
      Integrable (fun y : Icc (-1 : ℝ) 1 => (y : ℝ) ^ n) κ := fun κ _ n =>
    .of_bound (measurable_subtype_coe.pow_const n).aestronglyMeasurable 1 (ae_of_all _ fun y => by
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (habs y))
  set M := fun (κ : Measure (Icc (-1 : ℝ) 1)) (n : ℕ) => ∫ y, (y : ℝ) ^ n ∂κ with hM
  have hMB : ∀ (κ : Measure (Icc (-1 : ℝ) 1)) [IsProbabilityMeasure κ] (n : ℕ),
      |M κ n| ≤ 1 := fun κ _ n => by
    change |∫ y, (y : ℝ) ^ n ∂κ| ≤ 1
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (μ := κ) (C := 1)
      (f := fun y : Icc (-1 : ℝ) 1 => (y : ℝ) ^ n) (ae_of_all _ fun y => ?_)).trans_eq (by simp)
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (habs y)
  -- the power series of the link kernel
  have hser : ∀ (κ : Measure (Icc (-1 : ℝ) 1)) [IsProbabilityMeasure κ] (x : Icc (-1 : ℝ) 1),
      HasSum (fun n : ℕ => (-(t * x)) ^ (n + 1) / (n + 1) * M κ (n + 1))
        (log (cosh J) - ∫ y, log (cosh J + (x : ℝ) * y * sinh J) ∂κ) := by
    intro κ _ x
    have hz : ∀ y : Icc (-1 : ℝ) 1, |-(t * x * y)| ≤ |t| := fun y => by
      rw [abs_neg, abs_mul, abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (habs y)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (habs x))
    have hlog : ∀ y : Icc (-1 : ℝ) 1,
        log (cosh J + (x : ℝ) * y * sinh J) = log (cosh J) + log (1 - -(t * x * y)) :=
      fun y => by
        have h1 := abs_lt.1 ((hz y).trans_lt ht1)
        rw [cosh_add_mul_sinh, log_mul (cosh_pos J).ne' (by rw [← ht]; nlinarith [h1.1, h1.2]),
          ← ht, sub_neg_eq_add, mul_comm ((x : ℝ) * y), ← mul_assoc]
    have hsum : HasSum (fun n : ℕ => ∫ y, (-(t * x * (y : ℝ))) ^ (n + 1) / (n + 1) ∂κ)
        (∫ y, -log (1 - -(t * x * (y : ℝ))) ∂κ) := by
      refine hasSum_integral_of_dominated_convergence (fun n _ => |t| ^ (n + 1))
        (fun n => (by fun_prop : Measurable fun y : Icc (-1 : ℝ) 1 =>
          (-(t * x * (y : ℝ))) ^ (n + 1) / (n + 1)).aestronglyMeasurable)
        (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun _ => ?_) (integrable_const _)
        (ae_of_all _ fun y => hasSum_pow_div_log_of_abs_lt_one ((hz y).trans_lt ht1))
      · have h1 : (1 : ℝ) ≤ n + 1 := by
          have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
          linarith
        rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans h1)]
        exact (div_le_self (by positivity) h1).trans
          (pow_le_pow_left₀ (abs_nonneg _) (hz y) _)
      · exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (abs_nonneg _) ht1)
    have hL : Integrable (fun y : Icc (-1 : ℝ) 1 => log (1 - -(t * x * (y : ℝ)))) κ := by
      refine .of_bound (by fun_prop : Measurable fun y : Icc (-1 : ℝ) 1 =>
        log (1 - -(t * x * (y : ℝ)))).aestronglyMeasurable (|J| + |log (cosh J)|)
        (ae_of_all _ fun y => ?_)
      have hxy : |(x : ℝ) * y| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (habs y)).trans (habs x)
      rw [Real.norm_eq_abs, show log (1 - -(t * x * (y : ℝ))) =
        log (cosh J + (x : ℝ) * y * sinh J) - log (cosh J) by rw [hlog]; ring]
      exact (abs_sub _ _).trans (add_le_add (abs_log_cosh_add_mul_sinh_le hxy J) le_rfl)
    have hval : log (cosh J) - ∫ y, log (cosh J + (x : ℝ) * y * sinh J) ∂κ =
        ∫ y, -log (1 - -(t * x * (y : ℝ))) ∂κ := by
      rw [integral_neg, show (∫ y, log (cosh J + (x : ℝ) * y * sinh J) ∂κ) =
        ∫ y : Icc (-1 : ℝ) 1, (log (cosh J) + log (1 - -(t * x * (y : ℝ)))) ∂κ from
          integral_congr_ae (ae_of_all _ hlog), integral_add (integrable_const _) hL]
      simp
    rw [hval]
    refine hsum.congr_fun fun n => ?_
    rw [hM]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [neg_mul_eq_neg_mul, mul_pow]
    ring
  set a : ℕ → ℝ := fun n => (-t) ^ n / n * (M μ n - M ν n) with ha
  have ha0 : a = 0 := by
    refine eq_zero_of_hasSum_mul_pow_zero (C := 2) (fun n => ?_) fun x hx => ?_
    · have h1 : ‖(-t) ^ n / (n : ℝ)‖ ≤ 1 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        have h2 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
        rw [norm_div, norm_pow, norm_neg, Real.norm_eq_abs, Real.norm_natCast]
        exact (div_le_self (by positivity) h2).trans (pow_le_one₀ (abs_nonneg _) ht1.le)
      have h3 : ‖M μ n - M ν n‖ ≤ 2 :=
        (abs_sub _ _).trans ((add_le_add (hMB μ n) (hMB ν n)).trans_eq (by norm_num))
      rw [ha, norm_mul]
      exact (mul_le_mul h1 h3 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [Real.norm_eq_abs] at hx
      have hxI : x ∈ Icc (-1 : ℝ) 1 := abs_le.1 hx.le
      have hd := (hser μ ⟨x, hxI⟩).sub (hser ν ⟨x, hxI⟩)
      rw [h ⟨x, hxI⟩, sub_self] at hd
      have h0 : a 0 * x ^ 0 = 0 := by simp [ha]
      rw [← hasSum_nat_add_iff' 1, sum_range_one, h0, sub_zero]
      refine hd.congr_fun fun n => ?_
      simp only [ha]
      rw [show (-(t * x)) ^ (n + 1) = (-t) ^ (n + 1) * x ^ (n + 1) by rw [← mul_pow, neg_mul]]
      push_cast
      ring
  have hmom : ∀ n, M μ n = M ν n := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hM]
    have := congrFun ha0 n
    simp only [ha, Pi.zero_apply, mul_eq_zero, div_eq_zero_iff, pow_eq_zero_iff hn.ne', neg_eq_zero,
      ht0, Nat.cast_eq_zero, hn.ne', or_self, false_or] at this
    exact sub_eq_zero.1 this
  have hemb : MeasurableEmbedding (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) :=
    .subtype_coe measurableSet_Icc
  have hmap : μ.map Subtype.val = ν.map Subtype.val := by
    refine Measure.ext_of_integral_pow_eq (K := 1)
      (hemb.ae_map_iff.2 <| ae_of_all _ habs) (hemb.ae_map_iff.2 <| ae_of_all _ habs)
      fun n => ?_
    rw [hemb.integral_map, hemb.integral_map]
    exact hmom n
  rw [← hemb.comap_map μ, ← hemb.comap_map ν, hmap]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Stationarity of the population free entropy is the cavity recursion** (Krzakala–Zdeborová,
Section 4.3.4). Let `P` be a degree law with finite positive mean, `Pe` its excess degree law, and
`J ≠ 0`. A law `Q` of cavity magnetizations is a stationary point of the free entropy, in every
direction `(1 - ε) Q + ε Q'`, if and only if it is the law of the magnetization
`tanh (h + ∑ i < n, artanh (tanh J * m i))` produced from `n ∼ Pe` magnetizations `m i ∼ Q`. -/
theorem stationary_isingPopulationFreeEntropy_iff {P Pe : Measure ℕ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Pe] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {J : ℝ} (hJ : J ≠ 0)
    {h : Ω → ℝ} (hh : Measurable h) (hhi : Integrable h ρ)
    (hP : Integrable (fun n : ℕ => (n : ℝ)) P) (hc : ∫ n, (n : ℝ) ∂P ≠ 0)
    (hPe : ∀ G : ℕ → ℝ, (∃ M, ∀ n, |G n| ≤ M) →
      ∫ n, (n : ℝ) * G (n - 1) ∂P = (∫ n, (n : ℝ) ∂P) * ∫ n, G n ∂Pe)
    (Q : Measure (Icc (-1 : ℝ) 1)) [IsProbabilityMeasure Q] :
    (∀ (Q' : Measure (Icc (-1 : ℝ) 1)) [IsProbabilityMeasure Q'],
      HasDerivWithinAt
        (fun ε => populationFreeEntropy P ρ
          (fun n ω (y : Fin n → Icc (-1 : ℝ) 1) =>
            log (∑ s : ℤˣ, exp ((s : ℝ) * h ω) * ∏ i, (cosh J + (s : ℝ) * y i * sinh J)))
          (fun x x' : Icc (-1 : ℝ) 1 => log (cosh J + (x : ℝ) * x' * sinh J))
          (ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q'))
        0 (Icc 0 1) 0) ↔
      ((Pe.prod ρ).prod (Measure.infinitePi fun _ : ℕ => Q)).map
        (fun p => (⟨tanh (h p.1.2 + ∑ i : Fin p.1.1, artanh (tanh J * p.2 i)),
          (neg_one_lt_tanh _).le, (tanh_lt_one _).le⟩ : Icc (-1 : ℝ) 1)) = Q := by
  set F : (n : ℕ) → Ω → (Fin n → Icc (-1 : ℝ) 1) → ℝ := fun n ω y =>
    log (∑ s : ℤˣ, exp ((s : ℝ) * h ω) * ∏ i, (cosh J + (s : ℝ) * y i * sinh J)) with hFdef
  set K : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 → ℝ :=
    fun x x' => log (cosh J + (x : ℝ) * x' * sinh J) with hKdef
  set f : (n : ℕ) → Ω → (Fin n → Icc (-1 : ℝ) 1) → Icc (-1 : ℝ) 1 := fun n ω y =>
    ⟨tanh (h ω + ∑ i, artanh (tanh J * y i)), (neg_one_lt_tanh _).le, (tanh_lt_one _).le⟩
    with hfdef
  have habs : ∀ y : Icc (-1 : ℝ) 1, |(y : ℝ)| ≤ 1 := fun y => abs_le.2 y.2
  have hsgn : ∀ s : ℤˣ, |(s : ℝ)| = 1 := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have hsy : ∀ (s : ℤˣ) (y : Icc (-1 : ℝ) 1), |(s : ℝ) * y| ≤ 1 := fun s y => by
    rw [abs_mul, hsgn, one_mul]
    exact habs y
  have hpos : ∀ (s : ℤˣ) (y : Icc (-1 : ℝ) 1), 0 < cosh J + (s : ℝ) * y * sinh J := fun s y => by
    have hu : |(s : ℝ) * y * tanh J| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hsy s y)).trans_lt (abs_tanh_lt_one J)
    rw [cosh_add_mul_sinh]
    exact mul_pos (cosh_pos J) (by linarith [(abs_lt.1 hu).1])
  have hF : ∀ n, Measurable (uncurry (F n)) := fun n => by
    simp only [hFdef, uncurry_def]
    fun_prop
  have hf : ∀ n, Measurable (uncurry (f n)) := fun n => by
    refine Measurable.subtype_mk ?_
    have htanh : Measurable tanh := continuous_tanh.measurable
    fun_prop
  have hK : Measurable (uncurry K) := by
    simp only [hKdef, uncurry_def]
    fun_prop
  have hKB : ∀ x x', |K x x'| ≤ |J| := fun x x' =>
    abs_log_cosh_add_mul_sinh_le (by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (habs x')).trans (habs x)) J
  have hsymm : ∀ x x', K x x' = K x' x := fun x x' => by
    simp only [hKdef, mul_comm (x : ℝ)]
  -- adding a neighbour to a site multiplies its partition function by the one of a link
  have hpeel : ∀ n ω (i : Fin (n + 1)) x y,
      F (n + 1) ω (i.insertNth x y) = F n ω y + K x (f n ω y) := by
    intro n ω i x y
    set u : Fin n → ℝ := fun j => tanh J * y j with hu
    set θ := h ω + ∑ j, artanh (u j) with hθ
    set R := ∏ j, exp (log (cosh J) + log (1 - u j ^ 2) / 2) with hR
    have hu1 : ∀ j, |u j| < 1 := fun j => by
      rw [hu, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (habs (y j))).trans_lt (abs_tanh_lt_one J)
    have hfac : ∀ (s : ℤˣ) j, cosh J + (s : ℝ) * y j * sinh J =
        exp (log (cosh J) + log (1 - u j ^ 2) / 2) * exp ((s : ℝ) * artanh (u j)) := by
      intro s j
      have hsu : (s : ℝ) * u j ∈ Ioo (-1 : ℝ) 1 := by
        refine abs_lt.1 ?_
        rw [abs_mul, hsgn, one_mul]
        exact hu1 j
      have hsq : ((s : ℝ) * u j) ^ 2 = u j ^ 2 := by
        rw [mul_pow, ← sq_abs (s : ℝ), hsgn, one_pow, one_mul]
      have hodd : artanh ((s : ℝ) * u j) = (s : ℝ) * artanh (u j) := by
        rcases Int.units_eq_one_or s with rfl | rfl <;> simp [artanh_neg_eq_neg_artanh]
      rw [cosh_add_mul_sinh, ← exp_add, add_assoc, ← hsq, ← hodd,
        ← log_one_add_eq_log_one_sub_sq_div_two_add_artanh hsu, exp_add, exp_log (cosh_pos J),
        exp_log (by linarith [hsu.1])]
      simp only [hu]
      ring
    have hZ : ∀ s : ℤˣ, exp ((s : ℝ) * h ω) * ∏ j, (cosh J + (s : ℝ) * y j * sinh J) =
        R * exp ((s : ℝ) * θ) := fun s => by
      simp only [hfac, prod_mul_distrib, ← exp_sum, ← mul_sum, ← hR]
      rw [hθ, mul_add, exp_add]
      ring
    have hR0 : 0 < R := prod_pos fun j _ => exp_pos _
    have hsum : F n ω y = log (R * exp θ + R * exp (-θ)) := by
      simp only [hFdef, hZ]
      rw [sum_units_int]
      simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul]
    have hsum' : F (n + 1) ω (i.insertNth x y) =
        log (R * exp θ * (cosh J + x * sinh J) + R * exp (-θ) * (cosh J - x * sinh J)) := by
      have hsplit : ∀ s : ℤˣ, exp ((s : ℝ) * h ω) *
          ∏ j, (cosh J + (s : ℝ) * (i.insertNth (α := fun _ => Icc (-1 : ℝ) 1) x y j) * sinh J) =
          R * exp ((s : ℝ) * θ) * (cosh J + (s : ℝ) * x * sinh J) := fun s => by
        rw [Fin.prod_univ_succAbove _ i, ← hZ]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        ring
      simp only [hFdef, hsplit]
      rw [sum_units_int]
      simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
        ← sub_eq_add_neg]
    have hm : tanh θ = (exp θ - exp (-θ)) / (exp θ + exp (-θ)) := by
      rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
      field_simp
    have hden : 0 < exp θ + exp (-θ) := by positivity
    have hkey : R * exp θ * (cosh J + x * sinh J) + R * exp (-θ) * (cosh J - x * sinh J) =
        (R * exp θ + R * exp (-θ)) * (cosh J + x * tanh θ * sinh J) := by
      rw [hm]
      field_simp
      ring
    have hlink : 0 < cosh J + x * tanh θ * sinh J := by
      have hu' : |(x : ℝ) * tanh θ * tanh J| < 1 := by
        rw [abs_mul, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          ((mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_lt_one θ).le).trans
            (habs x))).trans_lt (abs_tanh_lt_one J)
      rw [cosh_add_mul_sinh]
      exact mul_pos (cosh_pos J) (by linarith [(abs_lt.1 hu').1])
    rw [hsum', hkey, log_mul (by positivity) hlink.ne', hsum]
  have hFB : ∀ n ω y, |F n ω y| ≤ (log 2 + |h ω|) + |J| * n := by
    intro n ω y
    set Pr := fun s : ℤˣ => ∏ i, (cosh J + (s : ℝ) * y i * sinh J) with hPr
    have hPrb : ∀ s, exp (-(|J| * n)) ≤ Pr s ∧ Pr s ≤ exp (|J| * n) := fun s => by
      have h1 : ∀ i, exp (-|J|) ≤ cosh J + (s : ℝ) * y i * sinh J ∧
          cosh J + (s : ℝ) * y i * sinh J ≤ exp |J| := fun i => by
        have h2 := abs_le.1 (abs_log_cosh_add_mul_sinh_le (hsy s (y i)) J)
        exact ⟨(le_log_iff_exp_le (hpos s (y i))).1 h2.1,
          (log_le_iff_le_exp (hpos s (y i))).1 h2.2⟩
      have hpow : ∀ a : ℝ, ∏ _i : Fin n, exp a = exp (a * n) := fun a => by
        rw [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul, mul_comm]
      refine ⟨?_, ?_⟩
      · rw [← neg_mul, ← hpow]
        exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ => (h1 i).1
      · rw [← hpow]
        exact prod_le_prod₀ (fun i _ => (hpos s (y i)).le) fun i _ => (h1 i).2
    have hZ : F n ω y = log (exp (h ω) * Pr 1 + exp (-h ω) * Pr (-1)) := by
      simp only [hFdef, hPr, sum_units_int, Units.val_one, Units.val_neg, Int.cast_one,
        Int.cast_neg, one_mul, neg_mul]
    have hlow : exp (-(|J| * n)) ≤ exp (h ω) * Pr 1 + exp (-h ω) * Pr (-1) := by
      have h1 : (1 : ℝ) ≤ exp (h ω) + exp (-h ω) := by
        have := add_one_le_exp (h ω)
        have := add_one_le_exp (-h ω)
        linarith
      calc exp (-(|J| * n)) ≤ (exp (h ω) + exp (-h ω)) * exp (-(|J| * n)) :=
            le_mul_of_one_le_left (exp_pos _).le h1
        _ ≤ _ := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (hPrb 1).1 (exp_pos _).le)
            (mul_le_mul_of_nonneg_left (hPrb (-1)).1 (exp_pos _).le)
    have hup : exp (h ω) * Pr 1 + exp (-h ω) * Pr (-1) ≤ exp (log 2 + |h ω| + |J| * n) := by
      rw [exp_add, exp_add, exp_log two_pos, two_mul, add_mul]
      exact add_le_add
        (mul_le_mul (exp_le_exp.2 (le_abs_self _)) (hPrb 1).2
          ((exp_pos _).le.trans (hPrb 1).1) (exp_pos _).le)
        (mul_le_mul (exp_le_exp.2 (neg_le_abs _)) (hPrb (-1)).2
          ((exp_pos _).le.trans (hPrb (-1)).1) (exp_pos _).le)
    have h0 := (exp_pos _).trans_le hlow
    have h2 := (le_log_iff_exp_le h0).2 hlow
    have h3 := (log_le_iff_le_exp h0).2 hup
    have : 0 ≤ log 2 + |h ω| := add_nonneg (log_nonneg one_le_two) (abs_nonneg _)
    rw [hZ]
    exact abs_le.2 ⟨by linarith, h3⟩
  set TQ := ((Pe.prod ρ).prod (Measure.infinitePi fun _ : ℕ => Q)).map
    (fun p => f p.1.1 p.1.2 fun i => p.2 i) with hTQ
  have hTm : Measurable fun p : (ℕ × Ω) × (ℕ → Icc (-1 : ℝ) 1) =>
      f p.1.1 p.1.2 fun i => p.2 i := by
    have h : Measurable fun q : ℕ × (Ω × (ℕ → Icc (-1 : ℝ) 1)) =>
        f q.1 q.2.1 fun i => q.2.2 i :=
      measurable_from_prod_countable_right fun n => (hf n).comp <|
        measurable_fst.prodMk <| Measurable.of_eval fun i =>
          (measurable_pi_apply (i : ℕ)).comp measurable_snd
    exact h.comp (((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have : IsProbabilityMeasure TQ := by
    rw [hTQ]
    infer_instance
  change (∀ (Q' : Measure (Icc (-1 : ℝ) 1)) [IsProbabilityMeasure Q'], HasDerivWithinAt
    (fun ε => populationFreeEntropy P ρ F K
      (ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q')) 0 (Icc 0 1) 0) ↔ TQ = Q
  have hderiv : ∀ (Q' : Measure (Icc (-1 : ℝ) 1)) [IsProbabilityMeasure Q'],
      HasDerivWithinAt (fun ε => populationFreeEntropy P ρ F K
          (ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q'))
        ((∫ n, (n : ℝ) ∂P) * ((∫ x', ((∫ x, K x x' ∂Q') - ∫ x, K x x' ∂Q) ∂TQ) -
          ∫ x', ((∫ x, K x x' ∂Q') - ∫ x, K x x' ∂Q) ∂Q)) (Icc 0 1) 0 := fun Q' _ =>
    hasDerivWithinAt_populationFreeEntropy_excess hF hf hpeel hK hKB hsymm
      ((integrable_const (log 2)).add hhi.abs) hFB hP Pe hPe
  refine ⟨fun hstat => ?_, fun hfix Q' _ => ?_⟩
  swap
  · simpa only [hfix, sub_self, mul_zero] using hderiv Q'
  set k₀ : Icc (-1 : ℝ) 1 → ℝ := fun x' => ∫ x, K x x' ∂Q with hk₀
  have hKi : ∀ (μ : Measure (Icc (-1 : ℝ) 1)) [IsProbabilityMeasure μ] x,
      Integrable (K x) μ := fun μ _ x =>
    .of_bound (hK.comp measurable_prodMk_left).aestronglyMeasurable |J|
      (ae_of_all _ fun x' => (Real.norm_eq_abs _).trans_le (hKB x x'))
  have hki : ∀ (μ : Measure (Icc (-1 : ℝ) 1)) [IsProbabilityMeasure μ], Integrable k₀ μ :=
    fun μ _ => .of_bound
      (hK.stronglyMeasurable.integral_prod_left' (μ := Q)).aestronglyMeasurable |J|
      (ae_of_all _ fun x' => (norm_integral_le_of_norm_le_const (μ := Q) (C := |J|)
        (f := fun x => K x x') (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le
          (hKB x x'))).trans_eq (by simp))
  have heq : ∀ x, (∫ x', K x x' ∂TQ) - ∫ x', k₀ x' ∂TQ =
      (∫ x', K x x' ∂Q) - ∫ x', k₀ x' ∂Q := fun x => by
    have h0 := (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)).eq_deriv _
      (hderiv (Measure.dirac x)) (hstat (Measure.dirac x))
    rw [mul_eq_zero, sub_eq_zero] at h0
    have h1 := h0.resolve_left hc
    simp only [integral_dirac] at h1
    rwa [integral_sub (hKi _ x) (hki _), integral_sub (hKi _ x) (hki _)] at h1
  have hzero : (⟨0, by norm_num, zero_le_one⟩ : Icc (-1 : ℝ) 1).1 = 0 := rfl
  have hconst : ∫ x', k₀ x' ∂TQ = ∫ x', k₀ x' ∂Q := by
    have h := heq ⟨0, by norm_num, zero_le_one⟩
    simp only [hKdef, zero_mul, add_zero, integral_const, probReal_univ, one_smul] at h
    exact sub_right_injective h
  refine ext_of_integral_log_cosh_add_mul_sinh hJ fun x => ?_
  have h := heq x
  rw [hconst] at h
  exact sub_left_injective h

/-- **The fully connected limit** of the cavity free entropy (Krzakala–Zdeborová, Section 4.3.4):
with `N` neighbours, coupling `β / N` and all magnetizations equal to `m`, the free entropy of the
population tends to `E log (2 cosh (β h + β m)) - β m² / 2`, the free entropy of the
random field Ising model. -/
theorem tendsto_isingPopulationFreeEntropy_dirac {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {h : Ω → ℝ} (hh : Measurable h) (hhi : Integrable h ρ) (β : ℝ) (m : Icc (-1 : ℝ) 1) :
    Filter.Tendsto
      (fun N : ℕ => populationFreeEntropy (Measure.dirac N) ρ
        (fun n ω (y : Fin n → Icc (-1 : ℝ) 1) =>
          log (∑ s : ℤˣ, exp ((s : ℝ) * (β * h ω)) *
            ∏ i, (cosh (β / N) + (s : ℝ) * y i * sinh (β / N))))
        (fun x x' : Icc (-1 : ℝ) 1 => log (cosh (β / N) + (x : ℝ) * x' * sinh (β / N)))
        (Measure.dirac m))
      Filter.atTop (nhds ((∫ ω, log (2 * cosh (β * h ω + β * m)) ∂ρ) - β * (m : ℝ) ^ 2 / 2)) := by
  have hm : |(m : ℝ)| ≤ 1 := abs_le.2 m.2
  set Z : ℕ → Ω → ℝ := fun N ω => ∑ s : ℤˣ, exp ((s : ℝ) * (β * h ω)) *
    (cosh (β / N) + (s : ℝ) * m * sinh (β / N)) ^ N with hZ
  have hΦ : ∀ N : ℕ, populationFreeEntropy (Measure.dirac N) ρ
      (fun n ω (y : Fin n → Icc (-1 : ℝ) 1) => log (∑ s : ℤˣ, exp ((s : ℝ) * (β * h ω)) *
        ∏ i, (cosh (β / N) + (s : ℝ) * y i * sinh (β / N))))
      (fun x x' : Icc (-1 : ℝ) 1 => log (cosh (β / N) + (x : ℝ) * x' * sinh (β / N)))
      (Measure.dirac m) =
      (∫ ω, log (Z N ω) ∂ρ) -
        (N : ℝ) * log (cosh (β / N) + (m : ℝ) ^ 2 * sinh (β / N)) / 2 := fun N => by
    have hpi : (Measure.pi fun _ : Fin N => Measure.dirac m) = Measure.dirac fun _ => m := by
      rw [← Measure.infinitePi_eq_pi, Measure.infinitePi_dirac]
    rw [populationFreeEntropy_def]
    simp only [integral_dirac, hpi, prod_const, card_univ, Fintype.card_fin, hZ, sq]
    ring
  simp only [hΦ]
  have hbase : ∀ (N : ℕ) (a : ℝ), |a| ≤ 1 →
      0 < cosh (β / N) + a * sinh (β / N) ∧
        (cosh (β / N) + a * sinh (β / N)) ^ N ≤ exp |β| := fun N a ha => by
    have hpos : 0 < cosh (β / N) + a * sinh (β / N) := by
      have hu : |a * tanh (β / N)| < 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans_lt (abs_tanh_lt_one _)
      rw [cosh_add_mul_sinh]
      exact mul_pos (cosh_pos _) (by linarith [(abs_lt.1 hu).1])
    refine ⟨hpos, ?_⟩
    have h1 : cosh (β / N) + a * sinh (β / N) ≤ exp |β / N| :=
      (log_le_iff_le_exp hpos).1 (abs_le.1 (abs_log_cosh_add_mul_sinh_le ha _)).2
    refine (pow_le_pow_left₀ hpos.le h1 N).trans ?_
    rw [← exp_nat_mul, exp_le_exp, abs_div, Nat.abs_cast]
    rcases eq_or_ne (N : ℝ) 0 with h0 | h0
    · simp [h0]
    · rw [mul_div_cancel₀ _ h0]
  have hsm : ∀ s : ℤˣ, |(s : ℝ) * m| ≤ 1 := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simpa using hm
  have hsite : Filter.Tendsto (fun N => ∫ ω, log (Z N ω) ∂ρ) Filter.atTop
      (nhds (∫ ω, log (2 * cosh (β * h ω + β * m)) ∂ρ)) := by
    have hZm : ∀ N, Measurable fun ω => log (Z N ω) := fun N => by
      simp only [hZ]
      fun_prop
    refine tendsto_integral_of_dominated_convergence (fun ω => log 2 + |β * h ω| + |β|)
      (fun N => (hZm N).aestronglyMeasurable)
      ((integrable_const _).add (hhi.const_mul β).abs |>.add (integrable_const _))
      (fun N => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · have h1 := hbase N (m : ℝ) hm
      have h2 := hbase N (-(m : ℝ)) (by rwa [abs_neg])
      have hZeq : Z N ω = exp (β * h ω) * (cosh (β / N) + (m : ℝ) * sinh (β / N)) ^ N +
          exp (-(β * h ω)) * (cosh (β / N) + -(m : ℝ) * sinh (β / N)) ^ N := by
        simp only [hZ]
        rw [sum_units_int]
        simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul]
      have hZpos : 0 < Z N ω := by
        rw [hZeq]
        exact add_pos (mul_pos (exp_pos _) (pow_pos h1.1 _)) (mul_pos (exp_pos _) (pow_pos h2.1 _))
      have hup : Z N ω ≤ exp (log 2 + |β * h ω| + |β|) := by
        rw [hZeq, exp_add, exp_add, exp_log two_pos, two_mul, add_mul]
        exact add_le_add
          (mul_le_mul (exp_le_exp.2 (le_abs_self _)) h1.2 (pow_nonneg h1.1.le _) (exp_pos _).le)
          (mul_le_mul (exp_le_exp.2 (neg_le_abs _)) h2.2 (pow_nonneg h2.1.le _) (exp_pos _).le)
      have hlow : exp (-(log 2 + |β * h ω| + |β|)) ≤ Z N ω := by
        have h3 : ∀ a : ℝ, |a| ≤ 1 → exp (-|β|) ≤ (cosh (β / N) + a * sinh (β / N)) ^ N :=
          fun a ha => by
            have h4 : exp (-|β / N|) ≤ cosh (β / N) + a * sinh (β / N) :=
              (le_log_iff_exp_le (hbase N a ha).1).1
                (abs_le.1 (abs_log_cosh_add_mul_sinh_le ha _)).1
            refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h4 N)
            rw [← exp_nat_mul, exp_le_exp, abs_div, Nat.abs_cast, mul_neg, neg_le_neg_iff]
            rcases eq_or_ne (N : ℝ) 0 with h0 | h0
            · simp [h0]
            · rw [mul_div_cancel₀ _ h0]
        rw [hZeq]
        refine le_trans ?_ (le_add_of_nonneg_right
          (mul_nonneg (exp_pos _).le (pow_nonneg h2.1.le _)))
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (h3 _ hm) (exp_pos _).le)
        rw [← exp_add, exp_le_exp]
        have := neg_abs_le (β * h ω)
        have := log_nonneg (one_le_two (α := ℝ))
        linarith
      rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨(le_log_iff_exp_le hZpos).2 hlow, (log_le_iff_le_exp hZpos).2 hup⟩
    · have hpow : ∀ a : ℝ, |a| ≤ 1 → Filter.Tendsto
          (fun N : ℕ => (cosh (β / N) + a * sinh (β / N)) ^ N) Filter.atTop (nhds (exp (β * a))) :=
        fun a ha => (tendsto_nat_mul_log_cosh_add_mul_sinh β a).rexp.congr fun N => by
          rw [exp_nat_mul, exp_log (hbase N a ha).1]
      have hlim : Filter.Tendsto (fun N => Z N ω) Filter.atTop
          (nhds (2 * cosh (β * h ω + β * m))) := by
        have h := tendsto_finsetSum (univ : Finset ℤˣ) fun s _ =>
          (hpow _ (hsm s)).const_mul (exp ((s : ℝ) * (β * h ω)))
        refine h.trans_eq (congrArg nhds ?_)
        rw [sum_units_int, cosh_eq]
        simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
          mul_neg, ← exp_add, neg_add]
        ring
      exact hlim.log (by positivity)
  exact hsite.sub (((tendsto_nat_mul_log_cosh_add_mul_sinh β _).div_const 2).trans_eq
    (by rw [mul_comm]))

end MeasureTheory
