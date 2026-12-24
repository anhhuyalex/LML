/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
public import LeanMachineLearning.ForMathlib.Analysis.Analytic.PowerSeriesZero
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Artanh
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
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

* `Real.exists_pos_forall_exp_mul_prod_cosh_add_mul_sinh`: the neighbours of an Ising spin act as
  a field;
* `Real.log_sum_units_exp_mul_prod_succAbove`: removing a neighbour of a site;
* `MeasureTheory.hasSum_log_cosh_sub_integral_log_cosh_add_mul_sinh`: the power series of the link
  kernel averaged over a law of magnetizations;
* `MeasureTheory.ext_of_integral_log_cosh_add_mul_sinh`: the link kernel separates laws of
  magnetizations;
* `MeasureTheory.stationary_isingPopulationFreeEntropy_iff`: stationarity is the cavity
  recursion;
* `MeasureTheory.tendsto_isingPopulationFreeEntropy_dirac`: the fully connected limit.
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

/-- **The neighbours of an Ising spin act as a field.** In a field `h` and with neighbours of
couplings `J i` and magnetizations `y i`, the weights of the two values `s = ±1` of the spin are
proportional to those of a spin in the field `h + ∑ i, artanh (tanh (J i) * y i)`. -/
theorem exists_pos_forall_exp_mul_prod_cosh_add_mul_sinh {ι : Type*} [Fintype ι] (h : ℝ)
    (J : ι → ℝ) {y : ι → ℝ} (hy : ∀ i, |y i| ≤ 1) :
    ∃ R, 0 < R ∧ ∀ s : ℤˣ, exp ((s : ℝ) * h) * ∏ i, (cosh (J i) + (s : ℝ) * y i * sinh (J i)) =
      R * exp ((s : ℝ) * (h + ∑ i, artanh (tanh (J i) * y i))) := by
  have hsgn (s : ℤˣ) : (s : ℝ) = 1 ∨ (s : ℝ) = -1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  refine ⟨∏ i, exp (log (cosh (J i)) + log (1 - (tanh (J i) * y i) ^ 2) / 2),
    prod_pos fun i _ => exp_pos _, fun s => ?_⟩
  have hfac (i : ι) : cosh (J i) + (s : ℝ) * y i * sinh (J i) =
      exp (log (cosh (J i)) + log (1 - (tanh (J i) * y i) ^ 2) / 2) *
        exp ((s : ℝ) * artanh (tanh (J i) * y i)) := by
    have hu : |tanh (J i) * y i| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hy i)).trans_lt (abs_tanh_lt_one _)
    have hsu : (s : ℝ) * (tanh (J i) * y i) ∈ Ioo (-1 : ℝ) 1 := by
      rcases hsgn s with hs | hs <;> rw [hs] <;> constructor <;> linarith [abs_lt.1 hu]
    have hsq : ((s : ℝ) * (tanh (J i) * y i)) ^ 2 = (tanh (J i) * y i) ^ 2 := by
      rcases hsgn s with hs | hs <;> rw [hs] <;> ring
    have hodd : artanh ((s : ℝ) * (tanh (J i) * y i)) = (s : ℝ) * artanh (tanh (J i) * y i) := by
      rcases hsgn s with hs | hs <;> simp [hs, artanh_neg_eq_neg_artanh]
    rw [cosh_add_mul_sinh, ← exp_add, add_assoc, ← hsq, ← hodd,
      ← log_one_add_eq_log_one_sub_sq_div_two_add_artanh hsu, exp_add, exp_log (cosh_pos _),
      exp_log (by linarith [hsu.1])]
    ring
  simp only [hfac, prod_mul_distrib, ← exp_sum, ← mul_sum, mul_add, exp_add]
  ring

/-- **Adding a neighbour to an Ising spin** of effective field `θ` multiplies its partition
function by that of a link between the new neighbour and a spin of magnetization `tanh θ`. -/
theorem sum_units_exp_mul_cosh_add_mul_sinh (θ J x : ℝ) :
    ∑ s : ℤˣ, exp ((s : ℝ) * θ) * (cosh J + (s : ℝ) * x * sinh J) =
      (∑ s : ℤˣ, exp ((s : ℝ) * θ)) * (cosh J + x * tanh θ * sinh J) := by
  have hc := (cosh_pos θ).ne'
  rw [Real.sum_units_int_exp_mul, sum_units_int, tanh_eq_sinh_div_cosh]
  simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul]
  rw [← cosh_add_sinh θ, ← cosh_sub_sinh θ]
  field_simp
  ring

/-- **Peeling a site**: the logarithm of the partition function of an Ising spin with `n + 1`
neighbours is that of the spin without the neighbour `i` plus that of a link between the
neighbour `i` and a spin of the magnetization produced by the other neighbours. -/
theorem log_sum_units_exp_mul_prod_succAbove {n : ℕ} (h J : ℝ) {y : Fin (n + 1) → ℝ}
    (hy : ∀ j, |y j| ≤ 1) (i : Fin (n + 1)) :
    log (∑ s : ℤˣ, exp ((s : ℝ) * h) * ∏ j, (cosh J + (s : ℝ) * y j * sinh J)) =
      log (∑ s : ℤˣ, exp ((s : ℝ) * h) *
        ∏ j, (cosh J + (s : ℝ) * y (i.succAbove j) * sinh J)) +
      log (cosh J + y i * tanh (h + ∑ j, artanh (tanh J * y (i.succAbove j))) * sinh J) := by
  obtain ⟨R, hR0, hR⟩ := exists_pos_forall_exp_mul_prod_cosh_add_mul_sinh h (fun _ => J)
    (y := fun j => y (i.succAbove j)) fun j => hy _
  set θ := h + ∑ j, artanh (tanh J * y (i.succAbove j)) with hθ
  have hlink : 0 < cosh J + y i * tanh θ * sinh J := cosh_add_mul_sinh_pos (by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_lt_one θ).le).trans (hy i)) J
  have hZ : (0 : ℝ) < ∑ s : ℤˣ, exp ((s : ℝ) * θ) :=
    sum_pos (fun _ _ => exp_pos _) univ_nonempty
  have hsplit (s : ℤˣ) : exp ((s : ℝ) * h) * ∏ j, (cosh J + (s : ℝ) * y j * sinh J) =
      R * (exp ((s : ℝ) * θ) * (cosh J + (s : ℝ) * y i * sinh J)) := by
    rw [Fin.prod_univ_succAbove _ i, mul_left_comm, hR]
    ring
  simp only [hsplit, hR, ← mul_sum]
  rw [sum_units_exp_mul_cosh_add_mul_sinh, ← mul_assoc, log_mul (mul_pos hR0 hZ).ne' hlink.ne']

/-- The logarithm of the partition function of an Ising spin in a field `h`, with neighbours of
coupling `J` and arbitrary magnetizations, is at most `log 2 + |h| + |J| n` in absolute value,
where `n` is the number of neighbours. -/
theorem abs_log_sum_units_exp_mul_prod_le {ι : Type*} [Fintype ι] (h J : ℝ) {y : ι → ℝ}
    (hy : ∀ i, |y i| ≤ 1) :
    |log (∑ s : ℤˣ, exp ((s : ℝ) * h) * ∏ i, (cosh J + (s : ℝ) * y i * sinh J))| ≤
      log 2 + |h| + |J| * Fintype.card ι := by
  have hsgn (s : ℤˣ) : |(s : ℝ)| = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have hsy (s : ℤˣ) i : |(s : ℝ) * y i| ≤ 1 := by
    rw [abs_mul, hsgn, one_mul]
    exact hy i
  have hpos (s : ℤˣ) i : 0 < cosh J + (s : ℝ) * y i * sinh J := cosh_add_mul_sinh_pos (hsy s i) J
  have hcard : Fintype.card ℤˣ = 2 := rfl
  have hb := abs_log_sum_exp_mul_le_of_forall (u := fun s : ℤˣ => (s : ℝ) * h) (M := |h|)
    (p := fun s => ∏ i, (cosh J + (s : ℝ) * y i * sinh J)) (b := |J| * Fintype.card ι)
    (fun s => by rw [abs_mul, hsgn, one_mul]) (fun s => prod_pos fun i _ => hpos s i) fun s => by
      rw [log_prod fun i _ => (hpos s i).ne', mul_comm]
      exact Finset.abs_sum_le_card_mul_of_abs_le _ fun i => abs_log_cosh_add_mul_sinh_le (hsy s i) J
  rwa [hcard, Nat.cast_ofNat] at hb

end Real

namespace MeasureTheory

/-- **The power series of the link kernel**: for a law `κ` of magnetizations with moments `M n`,
`log (cosh J) - ∫ log (cosh J + x y sinh J) ∂κ = ∑ n ≥ 1, (- x tanh J) ^ n / n * M n`. -/
theorem hasSum_log_cosh_sub_integral_log_cosh_add_mul_sinh (J : ℝ)
    (κ : Measure (Icc (-1 : ℝ) 1)) [IsProbabilityMeasure κ] {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ => (-(tanh J * x)) ^ (n + 1) / (n + 1) * ∫ y, (y : ℝ) ^ (n + 1) ∂κ)
      (log (cosh J) - ∫ y, log (cosh J + x * y * sinh J) ∂κ) := by
  have ht1 : |tanh J| < 1 := abs_tanh_lt_one J
  have hz (y : Icc (-1 : ℝ) 1) : |-(tanh J * x * y)| ≤ |tanh J| := by
    rw [abs_neg, abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (abs_le.2 y.property)).trans
      (mul_le_of_le_one_right (abs_nonneg _) hx)
  have hsum : HasSum (fun n : ℕ => ∫ y, (-(tanh J * x * (y : ℝ))) ^ (n + 1) / (n + 1) ∂κ)
      (∫ y, -log (1 - -(tanh J * x * (y : ℝ))) ∂κ) := by
    refine hasSum_integral_of_dominated_convergence (fun n _ => |tanh J| ^ (n + 1))
      (fun n => (by fun_prop : Measurable fun y : Icc (-1 : ℝ) 1 =>
        (-(tanh J * x * (y : ℝ))) ^ (n + 1) / (n + 1)).aestronglyMeasurable)
      (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun _ =>
        (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (abs_nonneg _) ht1))
      (integrable_const _) (ae_of_all _ fun y =>
        hasSum_pow_div_log_of_abs_lt_one ((hz y).trans_lt ht1))
    have h1 : (1 : ℝ) ≤ n + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans h1)]
    exact (div_le_self (by positivity) h1).trans (pow_le_pow_left₀ (abs_nonneg _) (hz y) _)
  have hlog (y : Icc (-1 : ℝ) 1) :
      -log (1 - -(tanh J * x * y)) = log (cosh J) - log (cosh J + x * y * sinh J) := by
    have h1 := abs_lt.1 ((hz y).trans_lt ht1)
    rw [cosh_add_mul_sinh, log_mul (cosh_pos J).ne' (by linarith [h1.2] : _ ≠ (0 : ℝ))]
    ring_nf
  have hL : Integrable (fun y : Icc (-1 : ℝ) 1 => log (cosh J + x * y * sinh J)) κ := by
    refine .of_bound (by fun_prop : Measurable fun y : Icc (-1 : ℝ) 1 =>
      log (cosh J + x * y * sinh J)).aestronglyMeasurable |J| (ae_of_all _ fun y => ?_)
    refine (Real.norm_eq_abs _).trans_le (abs_log_cosh_add_mul_sinh_le ?_ J)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 y.property)).trans hx
  simp only [hlog] at hsum
  rw [integral_sub (integrable_const _) hL, integral_const, probReal_univ, one_smul] at hsum
  refine hsum.congr_fun fun n => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [neg_mul_eq_neg_mul, mul_pow]
  ring

/-- **The link kernel separates laws of magnetizations**: for `J ≠ 0`, a law on `[-1, 1]` is
determined by the function `x ↦ ∫ log (cosh J + x y sinh J)`. -/
theorem ext_of_integral_log_cosh_add_mul_sinh {J : ℝ} (hJ : J ≠ 0)
    {μ ν : Measure (Icc (-1 : ℝ) 1)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ x : Icc (-1 : ℝ) 1, ∫ y, log (cosh J + (x : ℝ) * y * sinh J) ∂μ =
      ∫ y, log (cosh J + (x : ℝ) * y * sinh J) ∂ν) : μ = ν := by
  set t := tanh J with ht
  have ht1 : |t| < 1 := abs_tanh_lt_one J
  have ht0 : t ≠ 0 := fun h0 => hJ (tanh_injective (by rw [← ht, h0, tanh_zero]))
  have habs : ∀ y : Icc (-1 : ℝ) 1, |(y : ℝ)| ≤ 1 := fun y => abs_le.2 y.property
  set M := fun (κ : Measure (Icc (-1 : ℝ) 1)) (n : ℕ) => ∫ y, (y : ℝ) ^ n ∂κ with hM
  have hMB : ∀ (κ : Measure (Icc (-1 : ℝ) 1)) [IsProbabilityMeasure κ] (n : ℕ),
      |M κ n| ≤ 1 := fun κ _ n => by
    refine abs_integral_le_of_forall_abs_le κ fun y => ?_
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (habs y)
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
      have hd := (hasSum_log_cosh_sub_integral_log_cosh_add_mul_sinh J μ hx.le).sub
        (hasSum_log_cosh_sub_integral_log_cosh_add_mul_sinh J ν hx.le)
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
    .subtypeVal measurableSet_Icc
  have hmap : μ.map Subtype.val = ν.map Subtype.val :=
    Measure.ext_of_integral_pow_eq (K := 1) (hemb.ae_map_iff.2 <| ae_of_all _ habs)
      (hemb.ae_map_iff.2 <| ae_of_all _ habs) fun n => by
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
  have habs : ∀ y : Icc (-1 : ℝ) 1, |(y : ℝ)| ≤ 1 := fun y => abs_le.2 y.property
  have hF : ∀ n, Measurable (uncurry (F n)) := fun n => by
    simp only [hFdef, uncurry_def]
    fun_prop
  have hf : ∀ n, Measurable (uncurry (f n)) := fun n => by
    refine Measurable.subtype_mk ?_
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
    simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
      log_sum_units_exp_mul_prod_succAbove (h ω) J
        (y := fun j => (i.insertNth (α := fun _ => Icc (-1 : ℝ) 1) x y j : ℝ)) (fun j => habs _) i
  have hFB : ∀ n ω y, |F n ω y| ≤ (log 2 + |h ω|) + |J| * n := fun n ω y => by
    simpa only [Fintype.card_fin] using
      abs_log_sum_units_exp_mul_prod_le (h ω) J (y := fun i => (y i : ℝ)) fun i => habs (y i)
  have hA : Integrable (fun ω => log 2 + |h ω|) ρ := (integrable_const _).add hhi.abs
  refine ⟨fun hstat => ?_, fun hfix Q' _ => ?_⟩
  · refine ext_of_integral_log_cosh_add_mul_sinh hJ fun x => sub_eq_zero.1 ?_
    -- the mean link term is the same at `x` as at `0`, where the kernel is constant
    refine (integral_kernel_sub_eq_of_stationary hF hf hpeel hK hKB hsymm hA hFB hP hc Pe hPe
      (fun x => hstat (Measure.dirac x)) x ⟨0, by norm_num, zero_le_one⟩).trans ?_
    simp [hKdef]
  · have hd := hasDerivWithinAt_populationFreeEntropy_excess (Q := Q) (Q' := Q') hF hf hpeel hK
      hKB hsymm hA hFB hP Pe hPe
    rwa [hfix, sub_self, mul_zero] at hd

/-- **The site term of the fully connected limit**: a spin in the random field `g ω` with `N`
neighbours of magnetization `m` and coupling `β / N` has in the limit the free entropy
`E log (2 cosh (g + β m))` of a spin in the field `g + β m`. -/
theorem tendsto_integral_log_sum_units_exp_mul_pow {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {g : Ω → ℝ} (hg : Measurable g) (hgi : Integrable g ρ) (β : ℝ) {m : ℝ} (hm : |m| ≤ 1) :
    Filter.Tendsto (fun N : ℕ => ∫ ω, log (∑ s : ℤˣ, exp ((s : ℝ) * g ω) *
        (cosh (β / N) + (s : ℝ) * m * sinh (β / N)) ^ N) ∂ρ)
      Filter.atTop (nhds (∫ ω, log (2 * cosh (g ω + β * m)) ∂ρ)) := by
  have hsgn (s : ℤˣ) : |(s : ℝ)| = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have hsm (s : ℤˣ) : |(s : ℝ) * m| ≤ 1 := by rwa [abs_mul, hsgn, one_mul]
  refine tendsto_integral_of_dominated_convergence (fun ω => log 2 + |g ω| + |β|)
    (fun N => (by fun_prop : Measurable _).aestronglyMeasurable)
    ((integrable_const _).add hgi.abs |>.add (integrable_const _))
    (fun N => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · have hpos (s : ℤˣ) := cosh_add_mul_sinh_pos (hsm s) (β / N)
    have h := abs_log_sum_exp_mul_le_of_forall (u := fun s : ℤˣ => (s : ℝ) * g ω) (M := |g ω|)
      (p := fun s => (cosh (β / N) + (s : ℝ) * m * sinh (β / N)) ^ N) (b := |β|)
      (fun s => by rw [abs_mul, hsgn, one_mul]) (fun s => pow_pos (hpos s) _) fun s => by
        rw [log_pow, abs_mul, Nat.abs_cast]
        refine (mul_le_mul_of_nonneg_left (abs_log_cosh_add_mul_sinh_le (hsm s) _)
          (Nat.cast_nonneg N)).trans ?_
        rw [abs_div, Nat.abs_cast]
        rcases eq_or_ne (N : ℝ) 0 with h0 | h0
        · simp [h0]
        · rw [mul_div_cancel₀ _ h0]
    simpa using h
  · have h := tendsto_finsetSum (univ : Finset ℤˣ) fun s _ =>
      ((tendsto_nat_mul_log_cosh_add_mul_sinh β ((s : ℝ) * m)).rexp.congr fun N => by
        rw [exp_natCast_mul, exp_log (cosh_add_mul_sinh_pos (hsm s) _)]).const_mul
          (exp ((s : ℝ) * g ω))
    have hlim : ∑ s : ℤˣ, exp ((s : ℝ) * g ω) * exp (β * ((s : ℝ) * m)) =
        2 * cosh (g ω + β * m) := by
      rw [← Real.sum_units_int_exp_mul]
      exact sum_congr rfl fun s _ => by rw [← exp_add]; ring_nf
    rw [hlim] at h
    exact h.log (by positivity)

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
  have hsite := tendsto_integral_log_sum_units_exp_mul_pow (ρ := ρ) (hh.const_mul β)
    (hhi.const_mul β) β (abs_le.2 m.property)
  refine (hsite.sub (((tendsto_nat_mul_log_cosh_add_mul_sinh β ((m : ℝ) ^ 2)).div_const
    2))).congr fun N => ?_
  have hpi : (Measure.pi fun _ : Fin N => Measure.dirac m) = Measure.dirac fun _ => m := by
    rw [← Measure.infinitePi_eq_pi, Measure.infinitePi_dirac]
  rw [populationFreeEntropy_def]
  simp only [integral_dirac, hpi, prod_const, card_univ, Fintype.card_fin, sq]
  ring

end MeasureTheory
