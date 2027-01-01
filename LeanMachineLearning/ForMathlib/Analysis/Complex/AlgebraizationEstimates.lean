/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/

module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.SiegelsLemma
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Order
public import TauCeti.Analysis.Complex.Schwarz

/-!
# Estimates for the arithmetic algebraization criterion

Estimates on a power series with rational coefficients used in
`LeanMachineLearning/ForMathlib/Analysis/Complex/Algebraization`: Siegel's lemma for the
auxiliary polynomial, Schwarz and radius estimates.

The steps follow the proof of Proposition E.7 of
Jinzheng Li, Yuqi Li, Yidi Qi and Hao-Yu Sun, *Differential transcendence and
non-holonomicity of the three-dimensional Ising model*, arXiv:2612.02396.
-/

@[expose] public section

open Filter Metric Set Topology Polynomial

open scoped PowerSeries

namespace Complex

/-- The coefficients of the powers of a power series with `∑ ‖fₙ‖ ρⁿ ≤ B`. -/
theorem norm_coeff_pow_mul_pow_le {f : ℂ⟦X⟧} {ρ B : ℝ} (hρ : 0 ≤ ρ)
    (hB : ∀ N, ∑ n ∈ Finset.range N, ‖PowerSeries.coeff n f‖ * ρ ^ n ≤ B) (j l : ℕ) :
    ‖PowerSeries.coeff l (f ^ j)‖ * ρ ^ l ≤ B ^ j := by
  have hB0 : 0 ≤ B := by simpa using hB 0
  induction j generalizing l with
  | zero =>
    rw [pow_zero, pow_zero, PowerSeries.coeff_one]
    split_ifs with h <;> simp [h]
  | succ j ih =>
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      pow_succ']
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hρ _)).trans ?_
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum (g := fun k => ‖PowerSeries.coeff k f‖ * ρ ^ k * B ^ j)
      fun k hk => ?_) ?_
    · have hkl : k ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      calc ‖PowerSeries.coeff k f * PowerSeries.coeff (l - k) (f ^ j)‖ * ρ ^ l
          = ‖PowerSeries.coeff k f‖ * ρ ^ k
              * (‖PowerSeries.coeff (l - k) (f ^ j)‖ * ρ ^ (l - k)) := by
            rw [norm_mul, ← pow_mul_pow_sub ρ hkl]; ring
        _ ≤ ‖PowerSeries.coeff k f‖ * ρ ^ k * B ^ j := by gcongr; exact ih _
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hB _) (pow_nonneg hB0 _)

/-- The Taylor coefficients of a function given near `0` by a power series. -/
theorem iteratedDeriv_eq_factorial_mul_of_hasSum {g : ℂ → ℂ} {a : ℕ → ℂ}
    (hs : ∀ᶠ z in 𝓝 0, HasSum (fun n => a n * z ^ n) (g z)) (n : ℕ) :
    iteratedDeriv n g 0 = n.factorial * a n := by
  have hps : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hs] with z hz
    simpa [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm] using hz
  have h := hps.eq_formalMultilinearSeries hps.analyticAt.hasFPowerSeriesAt
  rw [FormalMultilinearSeries.ofScalars_series_eq_iff] at h
  rw [congrFun h n]
  exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n.factorial_ne_zero)).symm

/-- A function with a power series at `0` whose coefficients vanish below `t` is at most
`V (‖z‖ / r) ^ t` on a disk of radius `r` on which it is holomorphic and bounded by `V`. -/
theorem norm_le_mul_div_pow_of_hasSum {h : ℂ → ℂ} {a : ℕ → ℂ} {r V : ℝ} {t : ℕ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (ball 0 r))
    (hsum : ∀ᶠ z in 𝓝 0, HasSum (fun l => a l * z ^ l) (h z)) (ha : ∀ l < t, a l = 0)
    (hV : ∀ z ∈ ball (0 : ℂ) r, ‖h z‖ ≤ V) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    ‖h z‖ ≤ V * (‖z‖ / r) ^ t := by
  have hord : (t : ℕ∞) ≤ analyticOrderAt h 0 := by
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      (hh.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr)))).2 fun l hl => ?_
    rw [Complex.iteratedDeriv_eq_factorial_mul_of_hasSum hsum, ha l hl, mul_zero]
  simpa using Complex.norm_le_mul_div_pow_of_le_analyticOrderAt hh hV hord hz

/-- The radius at which the comparison of the two bounds is made. -/
theorem exists_radius_of_pos {κ c ρ D : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hρ : 0 < ρ) (hD : 0 < D)
    {m : ℕ} (hκm : 2 < κ * (m + 1)) (M : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ M ≤ R ∧ D ^ m ≤ R ^ κ * c ∧ 1 ≤ R ^ κ * c * ρ / D ^ (2 * m) ∧
      4 * R ^ 2 ≤ (R ^ κ * c * ρ / D ^ (2 * m)) ^ (m + 1) := by
  set C : ℝ := c * ρ / D ^ (2 * m) with hC
  have hC0 : 0 < C := by positivity
  have hex : 0 < κ * (m + 1) - 2 := by linarith
  have hev : ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ M ≤ R ∧ D ^ m / c ≤ R ^ κ ∧ 1 / C ≤ R ^ κ
      ∧ 4 / C ^ (m + 1) ≤ R ^ (κ * (m + 1) - 2) :=
    (eventually_ge_atTop 1).and <| (eventually_ge_atTop M).and <|
      ((tendsto_rpow_atTop hκ).eventually_ge_atTop _).and <|
      ((tendsto_rpow_atTop hκ).eventually_ge_atTop _).and <|
      (tendsto_rpow_atTop hex).eventually_ge_atTop _
  obtain ⟨R, h1, h2, h3, h4, h5⟩ := hev.exists
  have hR0 : 0 < R := one_pos.trans_le h1
  have e : R ^ κ * c * ρ / D ^ (2 * m) = R ^ κ * C := by rw [hC]; ring
  refine ⟨R, h1, h2, (div_le_iff₀ hc).1 h3, ?_, ?_⟩
  · rw [e]; exact (div_le_iff₀ hC0).1 h4
  rw [e, mul_pow, ← Real.rpow_mul_natCast hR0.le]
  rw [div_le_iff₀ (pow_pos hC0 _)] at h5
  refine (mul_le_mul_of_nonneg_right h5 (sq_nonneg R)).trans_eq ?_
  have : R ^ (κ * (m + 1) - 2) * R ^ 2 = R ^ (κ * ((m + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR0, Nat.cast_add_one]
    congr 1
    push_cast
    ring
  rw [← this]
  ring

/-- `4 ^ n` is not bounded by a polynomial of degree `4` in `n`. -/
theorem not_forall_four_pow_le (C : ℝ) : ¬ ∀ n : ℕ, (4 : ℝ) ^ n ≤ C * (n + 1) ^ 4 := by
  intro key
  have hlim : Tendsto (fun n : ℕ => C * 4 * (((n + 1 : ℕ) : ℝ) ^ 4 / 4 ^ (n + 1))) atTop (𝓝 0) := by
    have := (tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1 : ℝ) < 4)).comp
      (tendsto_add_atTop_nat 1)
    simpa using this.const_mul (C * 4)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  have e : C * 4 * (((n + 1 : ℕ) : ℝ) ^ 4 / 4 ^ (n + 1)) = C * (n + 1) ^ 4 / 4 ^ n := by
    rw [pow_succ (4 : ℝ), Nat.cast_add_one]
    field_simp
  rw [e, div_lt_one (by positivity)] at hn
  exact (key n).not_gt hn

end Complex

namespace PowerSeries

/-- The sum of a complex power series, as a function on `ℂ`. -/
noncomputable def sumComplex (f : ℚ⟦X⟧) (z : ℂ) : ℂ :=
  ∑' n, ((PowerSeries.coeff (R := ℚ) n f : ℚ) : ℂ) * z ^ n

/-- The common denominator up to degree `N` clears the coefficients of all powers. -/
theorem exists_intCast_eq_pow_mul_coeff_pow {f : ℚ⟦X⟧} {δ N : ℕ}
    (h : ∀ n ≤ N, ∃ k : ℤ, (δ : ℚ) * PowerSeries.coeff n f = k) (j l : ℕ) (hl : l ≤ N) :
    ∃ k : ℤ, (δ : ℚ) ^ j * PowerSeries.coeff l (f ^ j) = k := by
  induction j generalizing l with
  | zero => exact ⟨if l = 0 then 1 else 0, by rw [pow_zero, pow_zero, PowerSeries.coeff_one]; simp⟩
  | succ j ih =>
    rw [pow_succ' f, PowerSeries.coeff_mul, Finset.mul_sum]
    have (p : ℕ × ℕ) (hp : p ∈ Finset.HasAntidiagonal.antidiagonal l) : ∃ k : ℤ,
        (δ : ℚ) ^ (j + 1) * (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 (f ^ j)) = k := by
      rw [Finset.mem_antidiagonal] at hp
      obtain ⟨a, ha⟩ := h p.1 (by lia)
      obtain ⟨b, hb⟩ := ih p.2 (by lia)
      exact ⟨a * b, by rw [Int.cast_mul, ← ha, ← hb, pow_succ']; ring⟩
    choose k hk using this
    exact ⟨∑ p ∈ (Finset.HasAntidiagonal.antidiagonal l).attach, k p.val p.property, by
      rw [Int.cast_sum, ← Finset.sum_attach]
      exact Finset.sum_congr rfl fun p _ => hk p.val p.property⟩

/-- A nonzero rational number cleared by `δ` is at least `1 / δ`. -/
theorem one_le_mul_norm_of_intCast_eq {a : ℚ} (ha : a ≠ 0) {δ : ℕ} (hδ : 0 < δ)
    (h : ∃ k : ℤ, (δ : ℚ) * a = k) : 1 ≤ (δ : ℝ) * ‖(a : ℂ)‖ := by
  obtain ⟨k, hk⟩ := h
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero] at hk
    exact (mul_ne_zero (Nat.cast_ne_zero.2 hδ.ne') ha) hk
  have : (1 : ℝ) ≤ ‖(k : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hk0
  have e : (k : ℂ) = (δ : ℂ) * (a : ℂ) := by exact_mod_cast hk.symm
  rwa [e, norm_mul, Complex.norm_natCast] at this

theorem exists_intCast_eq_pow_mul_coeff_X_pow_mul {f : ℚ⟦X⟧} {δ N m j : ℕ}
    (h : ∀ n ≤ N, ∃ k : ℤ, (δ : ℚ) * PowerSeries.coeff n f = k) (hj : j ≤ m) (i l : ℕ)
    (hl : l ≤ N) :
    ∃ k : ℤ, (δ : ℚ) ^ m * PowerSeries.coeff l (PowerSeries.X ^ i * f ^ j) = k := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs
  swap
  · exact ⟨0, by simp⟩
  obtain ⟨k, hk⟩ := exists_intCast_eq_pow_mul_coeff_pow h j (l - i) (by lia)
  exact ⟨δ ^ (m - j) * k, by
    push_cast
    rw [← hk, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]⟩
/-- The bound for one entry of the matrix of the linear system in Siegel's lemma. -/
theorem norm_intCast_le_of_coeff_X_pow_mul {f : ℚ⟦X⟧} {ρ B : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hB1 : 1 ≤ B) (hB : ∀ N, ∑ n ∈ Finset.range N, ‖((PowerSeries.coeff n f : ℚ) : ℂ)‖ * ρ ^ n ≤ B)
    {m T δ i j l : ℕ} (hj : j ≤ m) (hl : l ≤ T) {k : ℤ}
    (hk : (k : ℚ) = (δ : ℚ) ^ m * PowerSeries.coeff l (PowerSeries.X ^ i * f ^ j)) :
    ‖(k : ℂ)‖ ≤ (δ : ℝ) ^ m * B ^ m / ρ ^ T := by
  have key : ‖((PowerSeries.coeff l (PowerSeries.X ^ i * f ^ j) : ℚ) : ℂ)‖ * ρ ^ T ≤ B ^ m := by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with h
    swap
    · simp only [Rat.cast_zero, norm_zero, zero_mul]; positivity
    have hc := Complex.norm_coeff_pow_mul_pow_le (f := f.map (algebraMap ℚ ℂ)) hρ.le (B := B)
      (fun N => by simpa using hB N) j (l - i)
    rw [← map_pow, PowerSeries.coeff_map] at hc
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ1
      (by lia : l - i ≤ T)) (norm_nonneg _)).trans ?_
    exact (by simpa using hc : _ ≤ B ^ j).trans (pow_le_pow_right₀ hB1 hj)
  have e : (k : ℂ) = (δ : ℂ) ^ m
      * ((PowerSeries.coeff l (PowerSeries.X ^ i * f ^ j) : ℚ) : ℂ) := by exact_mod_cast hk
  rw [e, norm_mul, norm_pow, Complex.norm_natCast, le_div_iff₀ (pow_pos hρ _), mul_assoc]
  exact mul_le_mul_of_nonneg_left key (by positivity)

open Matrix in
attribute [local instance] Matrix.seminormedAddCommGroup in
/-- **The auxiliary polynomial** (Siegel's lemma): a nonzero integer polynomial in `z` and `f`, of
degrees at most `n` and `m`, vanishing to order `T ≤ (m + 1)(n + 1) / 2`. -/
theorem exists_intVec_coeff_sum_eq_zero {f : ℚ⟦X⟧} {ρ B : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hB1 : 1 ≤ B) (hB : ∀ N, ∑ n ∈ Finset.range N, ‖((PowerSeries.coeff n f : ℚ) : ℂ)‖ * ρ ^ n ≤ B)
    (m n T δ : ℕ) (hδ : 0 < δ) (hint : ∀ l ≤ T, ∃ k : ℤ, (δ : ℚ) * PowerSeries.coeff l f = k)
    (hT0 : 0 < T) (hT : 2 * T ≤ (m + 1) * (n + 1)) :
    ∃ c : Fin (n + 1) × Fin (m + 1) → ℤ, c ≠ 0 ∧
      (∀ p, ‖(c p : ℂ)‖ ≤ ((m + 1) * (n + 1) : ℕ) * ((δ : ℝ) ^ m * B ^ m / ρ ^ T)) ∧
      ∀ l < T, PowerSeries.coeff l (∑ p : Fin (n + 1) × Fin (m + 1),
        PowerSeries.C (c p : ℚ) * (PowerSeries.X ^ (p.1 : ℕ) * f ^ (p.2 : ℕ))) = 0 := by
  have hcl (l : Fin T) (p : Fin (n + 1) × Fin (m + 1)) : ∃ k : ℤ,
      (δ : ℚ) ^ m * PowerSeries.coeff (l : ℕ) (PowerSeries.X ^ (p.1 : ℕ) * f ^ (p.2 : ℕ)) = k :=
    exists_intCast_eq_pow_mul_coeff_X_pow_mul hint (Nat.lt_succ_iff.1 p.2.isLt) p.1 l
      (by have := l.isLt; lia)
  choose A hA using hcl
  set M : Matrix (Fin T) (Fin (n + 1) × Fin (m + 1)) ℤ := Matrix.of A with hM
  set Λ : ℝ := (δ : ℝ) ^ m * B ^ m / ρ ^ T with hΛ
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ, one_le_div (pow_pos hρ _)]
    exact (pow_le_one₀ hρ.le hρ1).trans (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by exact_mod_cast hδ)) (one_le_pow₀ hB1))
  have hnorm : ‖M‖ ≤ Λ := by
    refine (Matrix.norm_le_iff (by positivity)).2 fun l p => ?_
    rw [hM, Matrix.of_apply, Int.norm_eq_abs, ← Complex.norm_intCast, hΛ]
    exact norm_intCast_le_of_coeff_X_pow_mul hρ hρ1 hB1 hB (Nat.lt_succ_iff.1 p.2.isLt) l.isLt.le
      (hA l p).symm
  have hcard : Fintype.card (Fin (n + 1) × Fin (m + 1)) = (m + 1) * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  obtain ⟨c, hc0, hMc, hcn⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le M
    (by rw [Fintype.card_fin, hcard]; lia) (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin, hcard] at hcn
  refine ⟨c, hc0, fun p => ?_, fun l hl => ?_⟩
  · have hbase : 1 ≤ (((m + 1) * (n + 1) : ℕ) : ℝ) * max 1 ‖M‖ :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos m.succ_pos n.succ_pos)
        (le_max_left _ _)
    have hexp : (T : ℝ) / ((((m + 1) * (n + 1) : ℕ) : ℝ) - T) ≤ 1 := by
      have : (2 : ℝ) * T ≤ (((m + 1) * (n + 1) : ℕ) : ℝ) := by exact_mod_cast hT
      have hT' : (0 : ℝ) < T := by exact_mod_cast hT0
      rw [div_le_one (by linarith)]
      linarith
    rw [Complex.norm_intCast, ← Int.norm_eq_abs]
    refine (norm_le_pi_norm c p).trans (hcn.trans ?_)
    refine (Real.rpow_le_rpow_of_exponent_le hbase hexp).trans ?_
    rw [Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (max_le hΛ1 hnorm) (Nat.cast_nonneg _)
  · have h0 : ∑ p, A ⟨l, hl⟩ p * c p = 0 := congrFun hMc ⟨l, hl⟩
    have hδm : (δ : ℚ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hδ.ne')
    refine (mul_eq_zero.1 ?_).resolve_left hδm
    rw [map_sum, Finset.mul_sum]
    have : ∀ p, (δ : ℚ) ^ m * PowerSeries.coeff l
        (PowerSeries.C (c p : ℚ) * (PowerSeries.X ^ (p.1 : ℕ) * f ^ (p.2 : ℕ)))
        = ((A ⟨l, hl⟩ p * c p : ℤ) : ℚ) := fun p => by
      rw [PowerSeries.coeff_C_mul, Int.cast_mul, ← hA]; ring
    simp only [this, ← Int.cast_sum, h0, Int.cast_zero]

/-- A power series over `ℚ` which is not algebraic over `ℚ[z]` satisfies no nontrivial integer
relation in `z` and `f`. -/
theorem sum_intCast_mul_ne_zero_of_transcendental {f : ℚ⟦X⟧} (hf : Transcendental ℚ[X] f)
    {m n : ℕ} {c : Fin (n + 1) × Fin (m + 1) → ℤ} (hc : c ≠ 0) :
    ∑ p : Fin (n + 1) × Fin (m + 1),
      PowerSeries.C (c p : ℚ) * (PowerSeries.X ^ (p.1 : ℕ) * f ^ (p.2 : ℕ)) ≠ 0 := by
  set Q : ℚ[X][X] := ∑ p : Fin (n + 1) × Fin (m + 1),
    Polynomial.monomial (p.2 : ℕ) (Polynomial.monomial (p.1 : ℕ) (c p : ℚ)) with hQ
  have hQ0 : Q ≠ 0 := by
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hc
    intro h
    have hco (q : Fin (n + 1) × Fin (m + 1)) : ((Polynomial.monomial (q.2 : ℕ)
        (Polynomial.monomial (q.1 : ℕ) (c q : ℚ))).coeff (p.2 : ℕ)).coeff (p.1 : ℕ)
        = if q = p then (c p : ℚ) else 0 := by
      by_cases hqp : q = p
      · rw [ite_eq_left hqp, hqp, Polynomial.coeff_monomial_same, Polynomial.coeff_monomial_same]
      rw [ite_eq_right hqp]
      by_cases h2 : (q.2 : ℕ) = p.2
      · have h1 : (q.1 : ℕ) ≠ p.1 := fun h1 =>
          hqp (Prod.ext (Fin.val_injective h1) (Fin.val_injective h2))
        rw [h2, Polynomial.coeff_monomial_same, Polynomial.coeff_monomial_of_ne _ h1.symm]
      · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm h2), Polynomial.coeff_zero]
    have := congrArg (fun q : ℚ[X][X] => (q.coeff (p.2 : ℕ)).coeff (p.1 : ℕ)) h
    simp only [hQ, Polynomial.finsetSum_coeff, Polynomial.coeff_zero, hco,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    exact hp (by exact_mod_cast this)
  have heval : Polynomial.aeval f Q = ∑ p : Fin (n + 1) × Fin (m + 1),
      PowerSeries.C (c p : ℚ) * (PowerSeries.X ^ (p.1 : ℕ) * f ^ (p.2 : ℕ)) := by
    rw [hQ, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Polynomial.aeval_monomial, PowerSeries.algebraMap_apply',
      ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Algebra.algebraMap_self, map_intCast, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_X, PowerSeries.map_id, id_eq, mul_assoc]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_intCast]
  rw [← heval]
  exact fun h => hf ⟨Q, hQ0, h⟩

/-- A power series whose terms are absolutely summable at radius `r` represents an analytic function
on the disk of radius `r`. -/
theorem hasSum_sumComplex {f : ℚ⟦X⟧} {r : ℝ}
    (hf : Summable fun n => ‖((PowerSeries.coeff n f : ℚ) : ℂ)‖ * r ^ n) {z : ℂ} (hz : ‖z‖ ≤ r) :
    Summable (fun n => ‖((PowerSeries.coeff n f : ℚ) : ℂ) * z ^ n‖) ∧
      HasSum (fun n => ((PowerSeries.coeff n f : ℚ) : ℂ) * z ^ n) (sumComplex f z) := by
  have hn : Summable fun n => ‖((PowerSeries.coeff n f : ℚ) : ℂ) * z ^ n‖ := by
    refine hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [norm_mul, norm_pow]
    gcongr
  exact ⟨hn, hn.of_norm.hasSum⟩

theorem differentiableOn_sumComplex {f : ℚ⟦X⟧} {r : ℝ}
    (hf : Summable fun n => ‖((PowerSeries.coeff n f : ℚ) : ℂ)‖ * r ^ n) :
    DifferentiableOn ℂ (sumComplex f) (ball 0 r) := by
  refine Complex.differentiableOn_tsum_of_summable_norm hf
    (fun n => (by fun_prop : Differentiable ℂ fun z : ℂ =>
      ((PowerSeries.coeff n f : ℚ) : ℂ) * z ^ n).differentiableOn) isOpen_ball fun n z hz => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (mem_ball_zero_iff.1 hz).le _) (norm_nonneg _)

/-- The function represented by a finite sum `∑ c zⁱ f(z)ʲ` has the expected power series. -/
theorem hasSum_sum_mul_sumComplex_pow {f : ℚ⟦X⟧} {r : ℝ}
    (hf : Summable fun n => ‖((PowerSeries.coeff n f : ℚ) : ℂ)‖ * r ^ n) {ι : Type*} [Fintype ι]
    (c : ι → ℚ) (i j : ι → ℕ) {z : ℂ} (hz : ‖z‖ ≤ r) :
    HasSum (fun l => ((PowerSeries.coeff l (∑ p, PowerSeries.C (c p)
        * (PowerSeries.X ^ i p * f ^ j p)) : ℚ) : ℂ) * z ^ l)
      (∑ p, (c p : ℂ) * (z ^ i p * sumComplex f z ^ j p)) := by
  -- The series with absolutely summable terms at `z` form a ring on which evaluation is a sum.
  have hpow (k : ℕ) : Summable (fun l => ‖((PowerSeries.coeff l (f ^ k) : ℚ) : ℂ) * z ^ l‖) ∧
      HasSum (fun l => ((PowerSeries.coeff l (f ^ k) : ℚ) : ℂ) * z ^ l) (sumComplex f z ^ k) := by
    induction k with
    | zero =>
      have h0 (l : ℕ) (hl : l ≠ 0) : ((PowerSeries.coeff l (f ^ 0) : ℚ) : ℂ) * z ^ l = 0 := by
        rw [pow_zero, PowerSeries.coeff_one, ite_eq_right hl, Rat.cast_zero, zero_mul]
      refine ⟨summable_of_ne_finset_zero (s := {0}) fun l hl => ?_, ?_⟩
      · rw [h0 l (by simpa using hl), norm_zero]
      · simpa using hasSum_single 0 h0
    | succ k ih =>
      obtain ⟨hf1, hf2⟩ := hasSum_sumComplex hf hz
      have e (l : ℕ) : ((PowerSeries.coeff l (f ^ (k + 1)) : ℚ) : ℂ) * z ^ l
          = ∑ a ∈ Finset.range (l + 1), (((PowerSeries.coeff a f : ℚ) : ℂ) * z ^ a)
            * (((PowerSeries.coeff (l - a) (f ^ k) : ℚ) : ℂ) * z ^ (l - a)) := by
        rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Rat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← pow_mul_pow_sub z (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)), Rat.cast_mul]
        ring
      have hsum := summable_norm_sum_mul_range_of_summable_norm hf1 ih.1
      refine ⟨hsum.congr fun l => by rw [e l], ?_⟩
      have := hsum.of_norm.hasSum
      rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf1 ih.1, hf2.tsum_eq,
        ih.2.tsum_eq, ← pow_succ'] at this
      exact this.congr_fun e
  have hterm (p : ι) : HasSum (fun l => ((PowerSeries.coeff l (PowerSeries.C (c p)
      * (PowerSeries.X ^ i p * f ^ j p)) : ℚ) : ℂ) * z ^ l)
      ((c p : ℂ) * (z ^ i p * sumComplex f z ^ j p)) := by
    simp only [PowerSeries.coeff_C_mul, Rat.cast_mul, mul_assoc]
    refine HasSum.mul_left _ ?_
    refine (hasSum_nat_add_iff' (i p)).1 ?_
    rw [Finset.sum_eq_zero fun l hl => by
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.2 (Finset.mem_range.1 hl)),
        Rat.cast_zero,
        zero_mul], sub_zero]
    simp only [PowerSeries.coeff_X_pow_mul, pow_add]
    exact ((hpow (j p)).2.mul_left (z ^ i p)).congr_fun fun l => by ring
  simp only [map_sum, Rat.cast_sum, Finset.sum_mul]
  exact hasSum_sum fun p _ => hterm p

/-- The value of the auxiliary polynomial, multiplied by `q ^ m`, on the root space. -/
theorem norm_pow_mul_sum_le {m n : ℕ} {c : Fin (n + 1) × Fin (m + 1) → ℤ} {Λ R B : ℝ}
    (hc : ∀ p, ‖(c p : ℂ)‖ ≤ Λ) (hR : 1 ≤ R) (hB : 1 ≤ B) {q z w : ℂ} (hz : ‖z‖ ≤ R)
    (hq : ‖q‖ ≤ B) (hqw : ‖q * w‖ ≤ B) :
    ‖q ^ m * ∑ p, (c p : ℂ) * (z ^ (p.1 : ℕ) * w ^ (p.2 : ℕ))‖
      ≤ ((m + 1) * (n + 1) : ℕ) * (Λ * R ^ n * B ^ m) := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hc (0, 0))
  have hcard : Fintype.card (Fin (n + 1) × Fin (m + 1)) = (m + 1) * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  rw [Finset.mul_sum, ← hcard, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hj : (p.2 : ℕ) ≤ m := Nat.lt_succ_iff.1 p.2.isLt
  have e : q ^ m * ((c p : ℂ) * (z ^ (p.1 : ℕ) * w ^ (p.2 : ℕ)))
      = c p * z ^ (p.1 : ℕ) * ((q * w) ^ (p.2 : ℕ) * q ^ (m - p.2)) := by
    rw [mul_pow, ← pow_mul_pow_sub q hj]
    ring
  rw [e, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  have hzn : ‖z‖ ^ (p.1 : ℕ) ≤ R ^ n := (pow_le_pow_left₀ (norm_nonneg _) hz _).trans
    (pow_le_pow_right₀ hR (Nat.lt_succ_iff.1 p.1.isLt))
  have hw : ‖q * w‖ ^ (p.2 : ℕ) * ‖q‖ ^ (m - p.2) ≤ B ^ m := by
    rw [← pow_mul_pow_sub B hj]
    gcongr
  exact mul_le_mul (mul_le_mul (hc p) hzn (by positivity) hΛ) hw (by positivity) (by positivity)

/-- The final comparison of the two bounds for the leading coefficient. -/
theorem four_pow_le_of_leading_bounds {Z c ρ B B₀ R : ℝ} {D δ m n T t e : ℕ} (hc : 0 < c)
    (hρ : 0 < ρ) (hB : 1 ≤ B) (hB₀ : 1 ≤ B₀) (hR : 1 ≤ R) (hD : 0 < D) (hδ : δ ≤ D ^ (T + 1))
    (hTt : T ≤ t) (hTn : (m + 1) * n ≤ 2 * T) (hY : (D : ℝ) ^ m ≤ Z * c)
    (hX1 : 1 ≤ Z * c * ρ / (D : ℝ) ^ (2 * m))
    (hX : 4 * R ^ 2 ≤ (Z * c * ρ / (D : ℝ) ^ (2 * m)) ^ (m + 1))
    (h : (Z * c) ^ t * c ^ (e * m) ≤ (D : ℝ) ^ (m * (t + 1))
      * (((m + 1) * (n + 1) : ℕ) * ((((m + 1) * (n + 1) : ℕ) : ℝ)
        * ((δ : ℝ) ^ m * B ^ m / ρ ^ T) * R ^ n * B₀ ^ m))) :
    (4 : ℝ) ^ n
      ≤ ((D : ℝ) ^ (2 * m) / c ^ (e * m) * (m + 1) ^ 2 * B ^ m * B₀ ^ m) ^ 2 * (n + 1) ^ 4 := by
  set E : ℝ := (D : ℝ) ^ (2 * m) / c ^ (e * m) * (m + 1) ^ 2 * B ^ m * B₀ ^ m with hE
  set X : ℝ := Z * c * ρ / (D : ℝ) ^ (2 * m) with hXd
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  set Y : ℝ := Z * c / (D : ℝ) ^ m with hYd
  have hY1 : 1 ≤ Y := (one_le_div (pow_pos hD' _)).2 hY
  have hZc : Z * c = Y * (D : ℝ) ^ m := (div_mul_cancel₀ _ (pow_ne_zero _ hD'.ne')).symm
  have hXY : X = Y * ρ / (D : ℝ) ^ m := by
    rw [hXd, hZc, two_mul, pow_add]
    field_simp
  have hδm : (δ : ℝ) ^ m ≤ (D : ℝ) ^ (m * T) * (D : ℝ) ^ m := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (show (δ : ℝ) ≤ (D : ℝ) ^ (T + 1) by
      exact_mod_cast hδ) m).trans_eq ?_
    rw [← pow_mul, ← pow_add]
    ring_nf
  have hXT : X ^ T ≤ E * (n + 1) ^ 2 * R ^ n := by
    have h1 : Y ^ T * (D : ℝ) ^ (m * t) * c ^ (e * m) ≤ (D : ℝ) ^ (m * t)
        * ((D : ℝ) ^ (m * T) * (E * c ^ (e * m) * (n + 1) ^ 2 * R ^ n / ρ ^ T)) := by
      have hYT : Y ^ T ≤ Y ^ t := pow_le_pow_right₀ hY1 hTt
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hYT (by positivity))
        (by positivity)).trans ?_
      rw [pow_mul (D : ℝ) m t, ← mul_pow, ← hZc, ← pow_mul]
      refine h.trans ?_
      have e1 : E * c ^ (e * m) = (D : ℝ) ^ (2 * m) * (m + 1) ^ 2 * B ^ m * B₀ ^ m := by
        rw [hE]
        field_simp
      rw [e1, Nat.mul_succ, pow_add, two_mul m, pow_add, Nat.cast_mul, Nat.cast_add_one,
        Nat.cast_add_one]
      have e2 : (D : ℝ) ^ (m * t) * (D : ℝ) ^ m * ((m + 1) * (n + 1) * ((m + 1) * (n + 1)
            * ((δ : ℝ) ^ m * B ^ m / ρ ^ T) * R ^ n * B₀ ^ m))
          = (D : ℝ) ^ (m * t) * (D : ℝ) ^ m * ((m + 1) ^ 2 * (n + 1) ^ 2 * B ^ m * R ^ n
            * B₀ ^ m / ρ ^ T) * (δ : ℝ) ^ m := by ring
      rw [e2]
      refine (mul_le_mul_of_nonneg_left hδm (by positivity)).trans_eq ?_
      ring
    have h2 : Y ^ T * ρ ^ T ≤ E * (n + 1) ^ 2 * R ^ n * (D : ℝ) ^ (m * T) := by
      rw [← le_div_iff₀ (pow_pos hρ _)]
      refine le_of_mul_le_mul_right ?_ (mul_pos (pow_pos hD' (m * t)) (pow_pos hc (e * m)))
      refine le_of_eq_of_le (by ring) (h1.trans_eq (by ring))
    rw [hXY, div_pow, mul_pow, ← pow_mul, div_le_iff₀ (pow_pos hD' _)]
    exact h2
  have h4 : (4 : ℝ) ^ n * (R ^ n) ^ 2 ≤ E ^ 2 * (n + 1) ^ 4 * (R ^ n) ^ 2 := by
    calc (4 : ℝ) ^ n * (R ^ n) ^ 2 = (4 * R ^ 2) ^ n := by rw [mul_pow, pow_right_comm]
      _ ≤ (X ^ (m + 1)) ^ n := pow_le_pow_left₀ (by positivity) hX n
      _ = X ^ ((m + 1) * n) := (pow_mul _ _ _).symm
      _ ≤ X ^ (2 * T) := pow_le_pow_right₀ hX1 hTn
      _ = (X ^ T) ^ 2 := by rw [mul_comm, pow_mul]
      _ ≤ (E * (n + 1) ^ 2 * R ^ n) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hX1) _) hXT 2
      _ = E ^ 2 * (n + 1) ^ 4 * (R ^ n) ^ 2 := by ring
  exact le_of_mul_le_mul_right h4 (by positivity)

end PowerSeries
