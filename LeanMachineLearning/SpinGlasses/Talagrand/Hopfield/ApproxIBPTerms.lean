/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CavityDomination
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.Probability.GibbsReplicaComparison
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.InnerPowMoments
public import LeanMachineLearning.ForMathlib.Probability.Moments.SignQuadraticTruncatedMean

/-!
# Talagrand, Section 4.6: the error term of the approximate integration by parts

The approximate integration by parts in the sign `η_k` (Talagrand (4.198)–(4.200)) leaves an error
controlled by the third derivative `v'''` of `x ↦ ν_{t,x}(η_k f)`, where in `ν_{t,x}` the sign `η_k`
is frozen at `x ∈ [-1, 1]`. This file bounds that third derivative, which is
`hopfieldCavitySignError` (`CavityInterpolation.lean`), by a single replica average of fourth
powers of `u_k`, uniformly in `x`. This is the estimate before (4.210).

## Main results

* `sign_error_integrand_le`: the real-number core, every factor of the error integrand bounded by
  a power of `D = ∑_o |u_k(ρ^o)| + (E u_k⁴)^{1/4}`.
* `hopfieldCavitySignError_le`: at a frozen value `x`,
  `|v'''(x)| ≤ K t^{3/2} ⟨(1 + |g(ρ^j)|)(∑_o u_k(ρ^o)⁴ + ⟨u_k⁴⟩)⟩_{t,x}`.
* `hopfieldCavitySignError_le_integral_pi_option`: the same bound, uniform in `x ∈ [-1, 1]`, as one
  average of `(1 + |g(ρ^j)|) ∑_o u_k(ρ^o)⁴` over `n + 2` replicas of the unfrozen path.
* `integral_integral_integral_pi_one_add_abs_mul_le_gibbs`: the transfer to the Gibbs measure
  of the cavity system, `E_{e,z} ⟨(1 + |g(ρ^j)|) D⟩_t ≤ e^{C₀ + C₁ T} E ⟨D⟩_1` (Lemma 4.6.5 with
  `E₀ (1 + |g|)² ≤ 2 (1 + T + a²)`).

## Differences with the book

* The book writes `|v'''(x)| ≤ K E⟨∑_{ℓ ≤ n+3} (n_k^ℓ)⁴ (1 + |g^1_{t,x}|)⟩_{t,x}`, absorbing the
  centred cumulants by Hölder's inequality. Here the moments below the fourth are bounded by
  Lyapunov's inequality (`integral_rpow_le_integral_rpow_rpow`) and the fourth power of a sum by
  the power-mean inequality, and the averages `⟨u_k⁴⟩` become a fresh replica
  (`integral_pi_option_comp_some_mul_sum_eq`).
* Uniformity in `x` is proved by comparing the frozen and unfrozen paths, whose energies differ by
  at most `2|β|` (`integral_pi_tilted_le_exp_mul_of_abs_sub_le`); the book uses that `x` only
  enters through a bounded perturbation without stating the comparison.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

/-- The real-number core of `hopfieldCavitySignError_le`: every factor of the error integrand is
bounded by a power of `D`, which gives `t^{3/2} K (1 + G) D⁴`. -/
theorem sign_error_integrand_le {β t CΦ CΘ n Φv Θv W aj V c₂ c₃ g D : ℝ} (ht : 0 ≤ t)
    (hn : 0 ≤ n) (hD : 0 ≤ D) (hΦ : |Φv| ≤ CΦ) (hΘ : |Θv| ≤ CΘ) (hW : |W| ≤ n * D)
    (haj : |aj| ≤ D) (hV : |V| ≤ |β| * √t * n * D) (hc₂0 : 0 ≤ c₂)
    (hc₂ : c₂ ≤ (|β| * √t) ^ 2 * D ^ 2) (hc₃ : |c₃| ≤ 8 * (|β| * √t) ^ 3 * D ^ 3) :
    |(β * Φv * W + Θv * aj) + β * Θv * W * g| * (|V| ^ 3 + 3 * n * c₂ * |V| + n * |c₃|) +
        3 * |β * Θv * W * (√t * aj)| * (V ^ 2 + n * c₂) ≤
      t * √t * ((|β| * CΦ * n + CΘ + |β| * CΘ * n) * |β| ^ 3 * (n ^ 3 + 3 * n ^ 2 + 8 * n) +
        3 * |β| ^ 3 * CΘ * (n ^ 3 + n ^ 2)) * ((1 + |g|) * D ^ 4) := by
  have hCΦ : 0 ≤ CΦ := (abs_nonneg _).trans hΦ
  have hCΘ : 0 ≤ CΘ := (abs_nonneg _).trans hΘ
  have hst : 0 ≤ √t := Real.sqrt_nonneg t
  have hlam : (|β| * √t) ^ 3 = |β| ^ 3 * (t * √t) := by
    rw [mul_pow, show √t ^ 3 = √t ^ 2 * √t by ring, Real.sq_sqrt ht]
  have hl2' : (|β| * √t) ^ 2 = |β| ^ 2 * t := by rw [mul_pow, Real.sq_sqrt ht]
  set lam := |β| * √t with hlam'
  have hl0 : 0 ≤ lam := by positivity
  have hG : 0 ≤ |g| := abs_nonneg g
  -- the observable factor
  have h1 : |(β * Φv * W + Θv * aj) + β * Θv * W * g| ≤
      (|β| * CΦ * n + CΘ + |β| * CΘ * n) * D * (1 + |g|) := by
    have e1 : |β * Φv * W| ≤ |β| * CΦ * (n * D) := by
      rw [abs_mul, abs_mul]; gcongr
    have e2 : |Θv * aj| ≤ CΘ * D := by rw [abs_mul]; gcongr
    have e3 : |β * Θv * W * g| ≤ |β| * CΘ * (n * D) * |g| := by
      rw [abs_mul, abs_mul, abs_mul]; gcongr
    calc _ ≤ |β * Φv * W| + |Θv * aj| + |β * Θv * W * g| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ |β| * CΦ * (n * D) + CΘ * D + |β| * CΘ * (n * D) * |g| := by gcongr
      _ ≤ _ := by
          have hX : 0 ≤ |β| * CΦ * (n * D) := by positivity
          have hY : 0 ≤ CΘ * D := by positivity
          have hZ : 0 ≤ |β| * CΘ * (n * D) := by positivity
          nlinarith [mul_nonneg hX hG, mul_nonneg hY hG]
  -- the cumulant factor
  have h2 : |V| ^ 3 + 3 * n * c₂ * |V| + n * |c₃| ≤
      lam ^ 3 * D ^ 3 * (n ^ 3 + 3 * n ^ 2 + 8 * n) := by
    have hV3 : |V| ^ 3 ≤ (lam * n * D) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hV 3
    have hcV : 3 * n * c₂ * |V| ≤ 3 * n * (lam ^ 2 * D ^ 2) * (lam * n * D) := by gcongr
    have hc3 : n * |c₃| ≤ n * (8 * lam ^ 3 * D ^ 3) := by gcongr
    calc _ ≤ (lam * n * D) ^ 3 + 3 * n * (lam ^ 2 * D ^ 2) * (lam * n * D) +
          n * (8 * lam ^ 3 * D ^ 3) := by linarith
      _ = _ := by ring
  -- the last term
  have h3 : 3 * |β * Θv * W * (√t * aj)| * (V ^ 2 + n * c₂) ≤
      3 * |β| * CΘ * (n * D) * (√t * D) * (lam ^ 2 * D ^ 2 * (n ^ 2 + n)) := by
    have hV2 : V ^ 2 ≤ (lam * n * D) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hV 2
    have hb : V ^ 2 + n * c₂ ≤ lam ^ 2 * D ^ 2 * (n ^ 2 + n) := by
      nlinarith [mul_le_mul_of_nonneg_left hc₂ hn]
    have ha : |β * Θv * W * (√t * aj)| ≤ |β| * CΘ * (n * D) * (√t * D) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hst]; gcongr
    have := mul_le_mul ha hb (by positivity) (by positivity)
    nlinarith
  have hK : 0 ≤ (|β| * CΦ * n + CΘ + |β| * CΘ * n) := by positivity
  calc _ ≤ (|β| * CΦ * n + CΘ + |β| * CΘ * n) * D * (1 + |g|) *
        (lam ^ 3 * D ^ 3 * (n ^ 3 + 3 * n ^ 2 + 8 * n)) +
        3 * |β| * CΘ * (n * D) * (√t * D) * (lam ^ 2 * D ^ 2 * (n ^ 2 + n)) :=
        add_le_add (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
    _ ≤ (|β| * CΦ * n + CΘ + |β| * CΘ * n) * D * (1 + |g|) *
        (lam ^ 3 * D ^ 3 * (n ^ 3 + 3 * n ^ 2 + 8 * n)) +
        3 * |β| * CΘ * (n * D) * (√t * D) * (lam ^ 2 * D ^ 2 * (n ^ 2 + n)) * (1 + |g|) := by
        have : 0 ≤ 3 * |β| * CΘ * (n * D) * (√t * D) * (lam ^ 2 * D ^ 2 * (n ^ 2 + n)) := by
          positivity
        nlinarith
    _ = _ := by
        rw [hlam, show (3 : ℝ) * |β| * CΘ * (n * D) * (√t * D) * (lam ^ 2 * D ^ 2 * (n ^ 2 + n)) =
          3 * |β| * CΘ * n * √t * lam ^ 2 * D ^ 4 * (n ^ 2 + n) by ring, hl2']
        ring

variable {α κ : Type*} [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α] [Nonempty α]

/-- **The sign error at a frozen value (Talagrand, before (4.210)).** With `|Φ| ≤ C_Φ`,
`|Θ| ≤ C_Θ` and `t ≥ 0`, the third derivative `hopfieldCavitySignError` at `x` is at most
`t^{3/2} K` times the `x`-frozen replica average of `(1 + |g(ρ^j)|)(∑_o u_k(ρ^o)⁴ + ⟨u_k⁴⟩)`. -/
theorem hopfieldCavitySignError_le [DecidableEq κ] {R : Type*} [Fintype R] (A : α → ℝ)
    (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ) (β h μ a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (η : κ → ℝ) (z : ℝ) {Φ Θ : (R → α × ℤˣ) → ℝ} {CΦ CΘ : ℝ} (hΦ : ∀ y, |Φ y| ≤ CΦ)
    (hΘ : ∀ y, |Θ y| ≤ CΘ) (j : R) (k : κ) (x : ℝ) :
    let P := hopfieldCavityPath A u w s β h μ a t (Function.update η k x) z
    let g : α × ℤˣ → ℝ := fun y =>
      √t * ∑ k' ∈ s, Function.update η k x k' * u k' y.1 + √(1 - t) * a * z
    let n : ℝ := Fintype.card (Option R)
    hopfieldCavitySignError A u w s β h μ a t η z Φ Θ j k x ≤
      t * √t * (((|β| * CΦ * n + CΘ + |β| * CΘ * n) * |β| ^ 3 * (n ^ 3 + 3 * n ^ 2 + 8 * n) +
        3 * |β| ^ 3 * CΘ * (n ^ 3 + n ^ 2)) * (n + 1) ^ 3) *
      ∫ τ, (1 + |g (τ (some j))|) * (∑ o, u k (τ o).1 ^ 4 + ∫ y, u k y.1 ^ 4 ∂P)
        ∂(Measure.pi fun _ : Option R => P) := by
  intro P g n
  have := Fintype.ofFinite α
  rw [hopfieldCavitySignError_def]
  extract_lets U m c V W
  set L : ℝ := |β| * √t with hL
  have hL0 : 0 ≤ L := by positivity
  have hn1 : (1 : ℝ) ≤ n := by
    simp only [n, Fintype.card_option, Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card R)]
  have hn0 : (0 : ℝ) ≤ n := zero_le_one.trans hn1
  have hI0 : 0 ≤ ∫ y, |u k y.1| ^ 4 ∂P := integral_nonneg fun _ => by positivity
  set ℓ : ℝ := (∫ y, |u k y.1| ^ 4 ∂P) ^ (4⁻¹ : ℝ) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.rpow_nonneg hI0 _
  -- Lyapunov's inequality `E |u|^p ≤ (E |u|⁴)^{p/4}`
  have hmom : ∀ p : ℕ, p ≤ 4 → ∫ y, |u k y.1| ^ p ∂P ≤ ℓ ^ p := fun p hp => by
    have h := (integral_rpow_le_integral_rpow_rpow (f := fun y : α × ℤˣ => |u k y.1|)
      (p := p) (q := 4) (μ := P) (Nat.cast_nonneg p) (by exact_mod_cast hp)
      (ae_of_all _ fun _ => abs_nonneg _) Integrable.of_finite).2
    simp only [Real.rpow_natCast, Real.rpow_ofNat] at h
    rw [hℓ, ← Real.rpow_natCast _ p, ← Real.rpow_mul hI0, inv_mul_eq_div]
    exact h
  have hunit : ∀ y : α × ℤˣ, |((y.2 : ℤ) : ℝ)| = 1 := fun y => by
    rcases Int.units_eq_one_or y.2 with h' | h' <;> simp [h']
  have hU : ∀ y, |U y| = L * |u k y.1| := fun y => by
    simp only [U, abs_mul, hunit, one_mul, hL, abs_of_nonneg (Real.sqrt_nonneg t)]
  have hUi : ∀ p : ℕ, ∫ y, |U y| ^ p ∂P = L ^ p * ∫ y, |u k y.1| ^ p ∂P := fun p => by
    simp only [hU, mul_pow]; exact integral_const_mul _ _
  have hm : |m| ≤ L * ℓ := by
    calc |m| ≤ ∫ y, |U y| ∂P := abs_integral_le_integral_abs
      _ = L * ∫ y, |u k y.1| ^ 1 ∂P := by simpa using hUi 1
      _ ≤ L * ℓ ^ 1 := mul_le_mul_of_nonneg_left (hmom 1 (by norm_num)) hL0
      _ = L * ℓ := by rw [pow_one]
  have hc2 : c 2 ≤ L ^ 2 * ℓ ^ 2 := by
    calc c 2 = ∫ y, (U y - ∫ y', U y' ∂P) ^ 2 ∂P := rfl
      _ ≤ ∫ y, (U y - 0) ^ 2 ∂P :=
          integral_sub_integral_sq_le_integral_sub_const_sq MemLp.of_discrete 0
      _ = ∫ y, |U y| ^ 2 ∂P := by simp only [sub_zero, sq_abs]
      _ ≤ L ^ 2 * ℓ ^ 2 := by
          rw [hUi 2]; exact mul_le_mul_of_nonneg_left (hmom 2 (by norm_num)) (by positivity)
  have hc20 : 0 ≤ c 2 := integral_nonneg fun y => by positivity
  have hc3 : |c 3| ≤ 8 * L ^ 3 * ℓ ^ 3 := by
    have hpt : ∀ y, |(U y - m) ^ 3| ≤ 4 * (|U y| ^ 3 + |m| ^ 3) := fun y => by
      rw [abs_pow]
      have h1 : |U y - m| ≤ |U y| + |m| := abs_sub _ _
      exact (pow_le_pow_left₀ (abs_nonneg _) h1 3).trans
        (add_pow_three_le (abs_nonneg _) (abs_nonneg _))
    have hm3 : |m| ^ 3 ≤ L ^ 3 * ℓ ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hm 3
    calc |c 3| ≤ ∫ y, |(U y - m) ^ 3| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ y, 4 * (|U y| ^ 3 + |m| ^ 3) ∂P :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = 4 * (L ^ 3 * ∫ y, |u k y.1| ^ 3 ∂P + |m| ^ 3) := by
          rw [integral_const_mul, integral_add Integrable.of_finite (integrable_const _),
            integral_const, probReal_univ, one_smul, hUi 3]
      _ ≤ 4 * (L ^ 3 * ℓ ^ 3 + L ^ 3 * ℓ ^ 3) := by
          gcongr
          exact hmom 3 (by norm_num)
      _ = 8 * L ^ 3 * ℓ ^ 3 := by ring
  -- the pointwise bound
  set K₀ : ℝ := (|β| * CΦ * n + CΘ + |β| * CΘ * n) * |β| ^ 3 * (n ^ 3 + 3 * n ^ 2 + 8 * n) +
    3 * |β| ^ 3 * CΘ * (n ^ 3 + n ^ 2) with hK₀
  have hCΦ : 0 ≤ CΦ := (abs_nonneg _).trans (hΦ (Classical.arbitrary _))
  have hCΘ : 0 ≤ CΘ := (abs_nonneg _).trans (hΘ (Classical.arbitrary _))
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hpt : ∀ τ : Option R → α × ℤˣ,
      |(β * Φ (fun r => τ (some r)) * W τ + Θ (fun r => τ (some r)) * u k (τ (some j)).1) +
        β * Θ (fun r => τ (some r)) * W τ * g (τ (some j))| * (|V τ| ^ 3 +
        3 * Fintype.card (Option R) * c 2 * |V τ| + Fintype.card (Option R) * |c 3|) +
        3 * |β * Θ (fun r => τ (some r)) * W τ * (√t * u k (τ (some j)).1)| *
          (V τ ^ 2 + Fintype.card (Option R) * c 2) ≤
      t * √t * (K₀ * (n + 1) ^ 3) * ((1 + |g (τ (some j))|) *
        (∑ o, u k (τ o).1 ^ 4 + ∫ y, u k y.1 ^ 4 ∂P)) := fun τ => by
    set D : ℝ := ∑ o, |u k (τ o).1| + ℓ with hD
    have hS0 : 0 ≤ ∑ o, |u k (τ o).1| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hD0 : 0 ≤ D := add_nonneg hS0 hℓ0
    have hle : ∀ o, |u k (τ o).1| ≤ ∑ o, |u k (τ o).1| := fun o =>
      Finset.single_le_sum (f := fun o => |u k (τ o).1|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ o)
    have hW : |W τ| ≤ n * D := by
      have hcard : (Fintype.card (Option R) : ℝ) = Fintype.card R + 1 := by
        rw [Fintype.card_option]; push_cast; ring
      have e1 : |∑ r, (((τ (some r)).2 : ℤ) : ℝ) * u k (τ (some r)).1| ≤
          ∑ o, |u k (τ o).1| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp only [abs_mul, hunit, one_mul]
        rw [Fintype.sum_option]
        exact le_add_of_nonneg_left (abs_nonneg _)
      have e2 : |(Fintype.card R : ℝ) * ((((τ none).2 : ℤ) : ℝ) * u k (τ none).1)| ≤
          Fintype.card R * ∑ o, |u k (τ o).1| := by
        rw [abs_mul, abs_mul, hunit, one_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (hle none) (Nat.cast_nonneg _)
      calc |W τ| ≤ _ := abs_sub _ _
        _ ≤ ∑ o, |u k (τ o).1| + Fintype.card R * ∑ o, |u k (τ o).1| := add_le_add e1 e2
        _ = n * ∑ o, |u k (τ o).1| := by simp only [n, hcard]; ring
        _ ≤ n * D := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hℓ0) hn0
    have haj : |u k (τ (some j)).1| ≤ D := (hle _).trans (le_add_of_nonneg_right hℓ0)
    have hV : |V τ| ≤ |β| * √t * n * D := by
      have e1 : |∑ o, U (τ o)| ≤ L * ∑ o, |u k (τ o).1| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        simp only [hU, Finset.mul_sum]
      calc |V τ| ≤ |∑ o, U (τ o)| + |(Fintype.card (Option R) : ℝ) * m| := abs_sub _ _
        _ ≤ L * ∑ o, |u k (τ o).1| + n * (L * ℓ) := by
            rw [abs_mul, Nat.abs_cast]; exact add_le_add e1 (mul_le_mul_of_nonneg_left hm hn0)
        _ ≤ L * n * D := by
            simp only [hD]; nlinarith [mul_nonneg hL0 hS0, mul_nonneg hL0 hℓ0]
    have hℓD : ℓ ≤ D := le_add_of_nonneg_left hS0
    have hcore := sign_error_integrand_le (g := g (τ (some j))) ht hn0 hD0
      (hΦ fun r => τ (some r)) (hΘ fun r => τ (some r)) hW haj hV hc20
      (by
        rw [← hL]
        exact hc2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ0 hℓD 2) (by positivity)))
      (by
        rw [← hL]
        exact hc3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ0 hℓD 3) (by positivity)))
    refine hcore.trans ?_
    -- `D⁴ ≤ (n + 1)³ (∑ u⁴ + E u⁴)`
    have hD4 : D ^ 4 ≤ (n + 1) ^ 3 * (∑ o, u k (τ o).1 ^ 4 + ∫ y, u k y.1 ^ 4 ∂P) := by
      have hpm := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Option (Option R))))
        (f := fun o => o.elim ℓ fun o => |u k (τ o).1|) (fun o _ => by
          cases o <;> simp [hℓ0]) 3
      have e1 : ∑ o : Option (Option R), o.elim ℓ (fun o => |u k (τ o).1|) =
          ℓ + ∑ o, |u k (τ o).1| := Fintype.sum_option _
      have e2 : ∑ o : Option (Option R), o.elim ℓ (fun o => |u k (τ o).1|) ^ (3 + 1) =
          ℓ ^ 4 + ∑ o, |u k (τ o).1| ^ 4 := Fintype.sum_option _
      rw [e1, e2, Finset.card_univ, Fintype.card_option] at hpm
      have hℓ4 : ℓ ^ 4 = ∫ y, u k y.1 ^ 4 ∂P := by
        have h := Real.rpow_inv_natCast_pow hI0 (n := 4) (by norm_num)
        rw [Nat.cast_ofNat] at h
        rw [hℓ, h]
        exact integral_congr_ae (ae_of_all _ fun y => Even.pow_abs (by decide) _)
      have hn' : ((Fintype.card (Option R) + 1 : ℕ) : ℝ) = n + 1 := by
        simp only [n]; push_cast; ring
      rw [hD, show ∑ o, |u k (τ o).1| + ℓ = ℓ + ∑ o, |u k (τ o).1| by ring]
      refine hpm.trans_eq ?_
      rw [hn', hℓ4]
      simp only [Even.pow_abs (by decide : Even 4)]
      ring
    calc t * √t * K₀ * ((1 + |g (τ (some j))|) * D ^ 4)
        ≤ t * √t * K₀ * ((1 + |g (τ (some j))|) *
          ((n + 1) ^ 3 * (∑ o, u k (τ o).1 ^ 4 + ∫ y, u k y.1 ^ 4 ∂P))) := by gcongr
      _ = _ := by ring
  refine (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq ?_
  exact integral_const_mul _ _

/-- Freezing one coordinate of `η` at `x` changes `∑_{k ∈ s} η_k u_k` by at most
`|x - η_k| |u_k|`. -/
theorem abs_sum_update_mul_sub_sum_mul_le [DecidableEq κ] (s : Finset κ) (η : κ → ℝ) (k : κ)
    (x : ℝ) (u : κ → ℝ) :
    |∑ k' ∈ s, Function.update η k x k' * u k' - ∑ k' ∈ s, η k' * u k'| ≤ |x - η k| * |u k| := by
  rw [← Finset.sum_sub_distrib]
  have hz : ∀ k' ∈ s, k' ≠ k → Function.update η k x k' * u k' - η k' * u k' = 0 :=
    fun k' _ hk' => by rw [Function.update_of_ne hk', sub_self]
  by_cases hk : k ∈ s
  · rw [Finset.sum_eq_single_of_mem k hk hz, Function.update_self, ← sub_mul, abs_mul]
  · rw [Finset.sum_eq_zero fun k' hk' => hz k' hk' fun h => hk (h ▸ hk')]
    simp only [abs_zero]; positivity

/-- **The sign error, uniformly in the frozen value.** For `|u_k| ≤ 1`, `t ∈ [0, 1]`, signs
`e` and `x ∈ [-1, 1]`, the bound of `hopfieldCavitySignError_le` holds with the unfrozen path at
`η = e`, up to the factor `3 e^{4(n+1)|β|}`, as one average over `n + 2` replicas. -/
theorem hopfieldCavitySignError_le_integral_pi_option [DecidableEq κ] {R : Type*} [Fintype R]
    (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ) (β h μ a : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (e : κ → ℤˣ) (z : ℝ) {Φ Θ : (R → α × ℤˣ) → ℝ} {CΦ CΘ : ℝ}
    (hΦ : ∀ y, |Φ y| ≤ CΦ) (hΘ : ∀ y, |Θ y| ≤ CΘ) (j : R) (k : κ) (hu : ∀ y, |u k y| ≤ 1)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    let P := hopfieldCavityPath A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) z
    let g : α × ℤˣ → ℝ := fun y =>
      √t * ∑ k' ∈ s, ((e k' : ℤ) : ℝ) * u k' y.1 + √(1 - t) * a * z
    let n : ℝ := Fintype.card (Option R)
    hopfieldCavitySignError A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) z Φ Θ j k x ≤
      t * √t * (((|β| * CΦ * n + CΘ + |β| * CΘ * n) * |β| ^ 3 * (n ^ 3 + 3 * n ^ 2 + 8 * n) +
        3 * |β| ^ 3 * CΘ * (n ^ 3 + n ^ 2)) * (n + 1) ^ 3) * (3 * Real.exp (4 * (n + 1) * |β|)) *
      ∫ τ, (1 + |g (τ (some (some j)))|) * ∑ o, u k (τ o).1 ^ 4
        ∂(Measure.pi fun _ : Option (Option R) => P) := by
  intro P g n
  have := Fintype.ofFinite α
  set η : κ → ℝ := fun k' => ((e k' : ℤ) : ℝ) with hη
  have hCΦ : 0 ≤ CΦ := (abs_nonneg _).trans (hΦ (Classical.arbitrary _))
  have hCΘ : 0 ≤ CΘ := (abs_nonneg _).trans (hΘ (Classical.arbitrary _))
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have ht0 : 0 ≤ t := ht.1
  refine (hopfieldCavitySignError_le A u w s β h μ a ht.1 η z hΦ hΘ j k x).trans ?_
  set Px := hopfieldCavityPath A u w s β h μ a t (Function.update η k x) z with hPx
  set gx : α × ℤˣ → ℝ := fun y =>
    √t * ∑ k' ∈ s, Function.update η k x k' * u k' y.1 + √(1 - t) * a * z with hgx
  have hconv := integral_pi_option_comp_some_mul_sum_eq (R := Option R) Px
    (fun σ => 1 + |gx (σ (some j))|) (fun y => u k y.1 ^ 4)
  beta_reduce at hconv
  rw [← hconv, mul_assoc _ (3 * Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hηk : |x - η k| ≤ 2 := by
    have : |η k| = 1 := by
      rcases Int.units_eq_one_or (e k) with h' | h' <;> simp [hη, h']
    calc |x - η k| ≤ |x| + |η k| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_le.2 ⟨hx.1, hx.2⟩) this.le
      _ = 2 := by norm_num
  have hst : √t ≤ 1 := Real.sqrt_le_one.mpr ht.2
  have hdiff : ∀ y : α, |∑ k' ∈ s, Function.update η k x k' * u k' y -
      ∑ k' ∈ s, η k' * u k' y| ≤ 2 := fun y =>
    (abs_sum_update_mul_sub_sum_mul_le s η k x (fun k' => u k' y)).trans
      (by nlinarith [hu y, abs_nonneg (u k y), abs_nonneg (x - η k)])
  -- the observable at `x` is at most three times the observable at `η`
  have hpt : ∀ τ : Option (Option R) → α × ℤˣ,
      (1 + |gx (τ (some (some j)))|) * ∑ o, u k (τ o).1 ^ 4 ≤
        3 * ((1 + |g (τ (some (some j)))|) * ∑ o, u k (τ o).1 ^ 4) := fun τ => by
    have hS : 0 ≤ ∑ o, u k (τ o).1 ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
    have hg : |gx (τ (some (some j)))| ≤ |g (τ (some (some j)))| + 2 := by
      have h1 : gx (τ (some (some j))) = g (τ (some (some j))) + √t *
          (∑ k' ∈ s, Function.update η k x k' * u k' (τ (some (some j))).1 -
            ∑ k' ∈ s, η k' * u k' (τ (some (some j))).1) := by
        simp only [hgx, g, hη]; ring
      rw [h1]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hst).trans (hdiff _)
    have : 1 + |gx (τ (some (some j)))| ≤ 3 * (1 + |g (τ (some (some j)))|) := by
      nlinarith [abs_nonneg (g (τ (some (some j))))]
    nlinarith
  -- the two paths have energies within `2 |β|`
  have hcmp := integral_pi_tilted_le_exp_mul_of_abs_sub_le (μ := Measure.count)
    (ι := Option (Option R))
    (E₀ := fun y : α × ℤˣ => A y.1 + ((y.2 : ℤ) : ℝ) *
      (β * (√t * ∑ k' ∈ s, η k' * u k' y.1 + √(1 - t) * a * z + t * w y.1 + (1 - t) * μ) + h))
    (E₁ := fun y : α × ℤˣ => A y.1 + ((y.2 : ℤ) : ℝ) *
      (β * (√t * ∑ k' ∈ s, Function.update η k x k' * u k' y.1 + √(1 - t) * a * z +
        t * w y.1 + (1 - t) * μ) + h))
    Integrable.of_finite (measurable_of_finite _) (C := 2 * |β|) (fun y => by
      have hunit : |((y.2 : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or y.2 with h' | h' <;> simp [h']
      have e1 : (A y.1 + ((y.2 : ℤ) : ℝ) * (β * (√t * ∑ k' ∈ s, Function.update η k x k' *
          u k' y.1 + √(1 - t) * a * z + t * w y.1 + (1 - t) * μ) + h)) -
          (A y.1 + ((y.2 : ℤ) : ℝ) * (β * (√t * ∑ k' ∈ s, η k' * u k' y.1 + √(1 - t) * a * z +
            t * w y.1 + (1 - t) * μ) + h)) = ((y.2 : ℤ) : ℝ) * (β * (√t *
          (∑ k' ∈ s, Function.update η k x k' * u k' y.1 - ∑ k' ∈ s, η k' * u k' y.1))) := by
        ring
      rw [e1, abs_mul, hunit, one_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)]
      have := hdiff y.1
      have h2 : √t * |∑ k' ∈ s, Function.update η k x k' * u k' y.1 -
          ∑ k' ∈ s, η k' * u k' y.1| ≤ 2 := (mul_le_of_le_one_left (abs_nonneg _) hst).trans this
      nlinarith [abs_nonneg β])
    (Y := fun τ => (1 + |g (τ (some (some j)))|) * ∑ o, u k (τ o).1 ^ 4)
    (fun τ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
    Integrable.of_finite
  have hcard : (2 * (Fintype.card (Option (Option R)) : ℝ) * (2 * |β|)) = 4 * (n + 1) * |β| := by
    simp only [n, Fintype.card_option]; push_cast; ring
  rw [hcard, ← hopfieldCavityPath_def, ← hopfieldCavityPath_def] at hcmp
  calc ∫ τ, (1 + |gx (τ (some (some j)))|) * ∑ o, u k (τ o).1 ^ 4
        ∂(Measure.pi fun _ : Option (Option R) => Px)
      ≤ ∫ τ, 3 * ((1 + |g (τ (some (some j)))|) * ∑ o, u k (τ o).1 ^ 4)
        ∂(Measure.pi fun _ : Option (Option R) => Px) :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = 3 * ∫ τ, (1 + |g (τ (some (some j)))|) * ∑ o, u k (τ o).1 ^ 4
        ∂(Measure.pi fun _ : Option (Option R) => Px) := integral_const_mul _ _
    _ ≤ 3 * (Real.exp (4 * (n + 1) * |β|) * ∫ τ, (1 + |g (τ (some (some j)))|) *
        ∑ o, u k (τ o).1 ^ 4 ∂(Measure.pi fun _ : Option (Option R) => P)) :=
        mul_le_mul_of_nonneg_left hcmp (by norm_num)
    _ = _ := by ring

/-- **The sign error weight under the Gibbs measure** (Talagrand, Section 4.6, the transfer of the
error terms (4.210) by Lemma 4.6.5). Let `D ≥ 0` depend only on the spins of `|R|` replicas, and
let `g = √t ∑_{k ∈ s} e_k u_k + √(1-t) a z` be the cavity field. Then the average of
`(1 + |g(ρ^j)|) D` under the cavity path at time `t ∈ [0, 1]` (uniform signs `e`, standard
Gaussian `z`) is at most `exp(C₀ + C₁ T)` times the Gibbs average (the path at `t = 1`) of `D`,
where `T` bounds `∑_{k ∈ s} u_k²` and `|w| ≤ C_w`. This is
`integral_integral_integral_pi_hopfieldCavityPath_le_gibbs` with no frozen signs, and
`E₀ (1 + |g|)² ≤ 2 (1 + T + a²)` by the orthogonality of the signs. -/
theorem integral_integral_integral_pi_one_add_abs_mul_le_gibbs [Fintype κ]
    {R : Type*} [Fintype R] (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ)
    (s : Finset κ) (β h μ a : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {Cw T : ℝ}
    (hw : ∀ y, |w y| ≤ Cw) (hT : ∀ y, ∑ k ∈ s, u k y ^ 2 ≤ T) (j : R) {D : (R → α) → ℝ}
    (hD : ∀ σ, 0 ≤ D σ) :
    let L : Measure (κ → ℤˣ) := Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)
    ∫ e, ∫ z, ∫ τ, (1 + |√t * ∑ k ∈ s, ((e k : ℤ) : ℝ) * u k (τ j).1 + √(1 - t) * a * z|) *
        D (fun r => (τ r).1)
        ∂(Measure.pi fun _ : R =>
          hopfieldCavityPath A u w s β h μ a t (fun k => ((e k : ℤ) : ℝ)) z)
        ∂(gaussianReal 0 1) ∂L ≤
      Real.exp (2 * Fintype.card R + 1 / 2 + 2 * Fintype.card R * (|β| * (Cw + |μ|) + |h|) +
          (3 * β ^ 2 * Fintype.card R ^ 2 + 1) * (T + a ^ 2) / 2) *
      ∫ e', ∫ σ, D (fun r => (σ r).1)
        ∂(Measure.pi fun _ : R =>
          hopfieldCavityPath A u w s β h μ a 1 (fun k => ((e' k : ℤ) : ℝ)) 0) ∂L := by
  intro L
  classical
  set n : ℝ := (Fintype.card R : ℝ) with hn
  set G : (κ → ℤˣ) → ℝ → α → ℝ := fun e z y =>
    √t * ∑ k ∈ s, ((e k : ℤ) : ℝ) * u k y + √(1 - t) * a * z with hG
  have hT0 : 0 ≤ T := (Finset.sum_nonneg fun k _ => sq_nonneg _).trans
    (hT (Classical.arbitrary α))
  have hf2 : ∀ (e : κ → ℤˣ) (σ : R → α × ℤˣ),
      MemLp (fun z => (1 + |G e z (σ j).1|) * D (fun r => (σ r).1)) 2 (gaussianReal 0 1) :=
    fun e σ => by
      refine MemLp.mul_const ((memLp_const 1).add ?_) _
      exact ((memLp_const _).add ((memLp_id_gaussianReal 2).const_mul _)).abs
  have key := integral_integral_integral_pi_hopfieldCavityPath_le_gibbs (R := R) A u w s β h μ a
    ht ∅ (fun _ => 0) (by simp) hw hT
    (f := fun e z σ => (1 + |G e z (σ j).1|) * D (fun r => (σ r).1))
    (fun e z σ => mul_nonneg (by positivity) (hD _)) hf2
  dsimp only at key
  simp only [Finset.notMem_empty, ite_false, Finset.card_empty, Nat.cast_zero, zero_div,
    add_zero, zero_add] at key
  refine key.trans ?_
  -- the second moment of `1 + |g|`
  have hE₀ : ∀ y : α, ∫ e, ∫ z, (1 + |G e z y|) ^ 2 ∂(gaussianReal 0 1) ∂L ≤
      2 * (1 + T + a ^ 2) := fun y => by
    have hz : ∀ e : κ → ℤˣ, ∫ z, (1 + |G e z y|) ^ 2 ∂(gaussianReal 0 1) ≤
        2 * (1 + ((√t * ∑ k ∈ s, ((e k : ℤ) : ℝ) * u k y) ^ 2 + (√(1 - t) * a) ^ 2)) :=
      fun e => by
        have hm : MemLp (fun z => G e z y) 2 (gaussianReal 0 1) :=
          (memLp_const _).add ((memLp_id_gaussianReal 2).const_mul _)
        have h := integral_add_mul_sq_gaussianReal (√t * ∑ k ∈ s, ((e k : ℤ) : ℝ) * u k y)
          (√(1 - t) * a) 0 1
        simp only [mul_zero, add_zero, NNReal.coe_one, mul_one] at h
        refine (integral_one_add_abs_sq_le hm).trans_eq ?_
        simp only [hG, mul_assoc] at h ⊢
        rw [h]
    have hmono : ∫ e, ∫ z, (1 + |G e z y|) ^ 2 ∂(gaussianReal 0 1) ∂L ≤
        ∫ e, 2 * (1 + (√t * ∑ k ∈ s, ((e k : ℤ) : ℝ) * u k y) ^ 2 + (√(1 - t) * a) ^ 2) ∂L :=
      integral_mono Integrable.of_finite Integrable.of_finite fun e => (hz e).trans_eq (by ring)
    refine hmono.trans ?_
    have hsq : ∀ e : κ → ℤˣ, (√t * ∑ k ∈ s, ((e k : ℤ) : ℝ) * u k y) ^ 2 =
        t * (∑ k ∈ s, ((e k : ℤ) : ℝ) * u k y) ^ 2 := fun e => by
      rw [mul_pow, Real.sq_sqrt ht.1]
    simp_rw [hsq]
    have i1 : Integrable (fun e : κ → ℤˣ => 1 + t * (∑ k ∈ s, ((e k : ℤ) : ℝ) * u k y) ^ 2) L :=
      Integrable.of_finite
    have i2 : Integrable (fun e : κ → ℤˣ => t * (∑ k ∈ s, ((e k : ℤ) : ℝ) * u k y) ^ 2) L :=
      Integrable.of_finite
    rw [integral_const_mul, integral_add i1 (integrable_const _),
      integral_add (integrable_const _) i2, integral_const_mul]
    have hsign := integral_pi_uniformOn_units_norm_sum_smul_sq s fun k => u k y
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul] at hsign
    rw [hsign, integral_const, integral_const]
    simp only [probReal_univ, one_smul]
    rw [mul_pow, Real.sq_sqrt (by linarith [ht.2])]
    have h1 : t * ∑ k ∈ s, u k y ^ 2 ≤ T := by
      have := hT y
      have h0 : 0 ≤ ∑ k ∈ s, u k y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [ht.1, ht.2]
    have h2 : (1 - t) * a ^ 2 ≤ a ^ 2 := by nlinarith [ht.1, sq_nonneg a]
    linarith
  -- the pointwise bound on the Gibbs side
  have hpt : ∀ σ : R → α × ℤˣ,
      √(∫ e, ∫ z, (∑ ε : R → ℤˣ, (1 + |G e z (σ j).1|) * D (fun r => (σ r).1)) ^ 2
          ∂(gaussianReal 0 1) ∂L) ≤
        Real.exp (n + (1 + T + a ^ 2) / 2) * D (fun r => (σ r).1) := fun σ => by
    have hcard : (Fintype.card (R → ℤˣ) : ℝ) = 2 ^ Fintype.card R := by
      simp [Fintype.card_units_int]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have hsplit : ∀ e z, (2 ^ Fintype.card R * ((1 + |G e z (σ j).1|) *
        D (fun r => (σ r).1))) ^ 2 = (2 ^ Fintype.card R * D (fun r => (σ r).1)) ^ 2 *
          (1 + |G e z (σ j).1|) ^ 2 := fun e z => by ring
    simp_rw [hsplit, integral_const_mul]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity [hD (fun r => (σ r).1)])]
    have hs : √(∫ e, ∫ z, (1 + |G e z (σ j).1|) ^ 2 ∂(gaussianReal 0 1) ∂L) ≤
        Real.exp ((1 + T + a ^ 2) / 2) := by
      rw [Real.exp_half]
      refine Real.sqrt_le_sqrt ((hE₀ _).trans ?_)
      rw [show 1 + T + a ^ 2 = 1 + (T + a ^ 2) by ring, Real.exp_add]
      have h1 := Real.add_one_le_exp (T + a ^ 2)
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h3 := Real.exp_pos (T + a ^ 2)
      nlinarith [mul_le_mul_of_nonneg_right h2 h3.le]
    have h2n : (2 : ℝ) ^ Fintype.card R ≤ Real.exp n := by
      rw [hn, ← Real.exp_one_pow]
      exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
    calc 2 ^ Fintype.card R * D (fun r => (σ r).1) *
          √(∫ e, ∫ z, (1 + |G e z (σ j).1|) ^ 2 ∂(gaussianReal 0 1) ∂L)
        ≤ Real.exp n * D (fun r => (σ r).1) * Real.exp ((1 + T + a ^ 2) / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2n (hD _)) hs (Real.sqrt_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (hD _))
      _ = Real.exp (n + (1 + T + a ^ 2) / 2) * D (fun r => (σ r).1) := by
          rw [Real.exp_add]; ring
  calc _ ≤ Real.exp (n + 2 * n * (|β| * (Cw + |μ|) + |h|) + 3 * β ^ 2 * a ^ 2 * n ^ 2 / 2 +
          3 / 2 * β ^ 2 * n ^ 2 * T) * ∫ e', ∫ σ, Real.exp (n + (1 + T + a ^ 2) / 2) *
            D (fun r => (σ r).1)
          ∂(Measure.pi fun _ : R =>
            hopfieldCavityPath A u w s β h μ a 1 (fun k => ((e' k : ℤ) : ℝ)) 0) ∂L := by
        refine mul_le_mul_of_nonneg_left (integral_mono Integrable.of_finite Integrable.of_finite
          fun e' => integral_mono Integrable.of_finite Integrable.of_finite fun σ => hpt σ)
          (Real.exp_pos _).le
    _ = _ := by
        simp_rw [integral_const_mul]
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring

end SpinGlasses
