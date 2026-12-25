/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Asymptotics.RpowTheta
public import LeanMachineLearning.Optimization.LinearRegression.RidgeRates

/-!
# Excess risk rates of kernel and random features ridge regression

For the spectrum `s_k = (k + 1) ^ (-α)`, target coefficients `θ_k² = (k + 1) ^ (-(1 + 2 α r))`,
ridge `λ = Θ(n ^ (1 - ℓ))` and `p = Θ(n ^ q)` random features, the deterministic equivalents of the
bias and of the variance are of the order of a power of `n`. With `t = min (ℓ / α) (min 1 q)`, the
effective regularisation is `Θ(n ^ (-α t))`, the variance `Θ(n ^ (-(1 - t)))` and the bias
`Θ(n ^ (-γ_B))`, `γ_B = min (2 α t min r 1) ((2 α min r (1 / 2) - 1) t + q)`.

## Main results

* `Real.isTheta_rpow_of_regularization`, `Real.isTheta_randomFeatures_regularization`: the order
  of the effective regularisation.
* `Real.isTheta_randomFeatures_risk`: the rates of random features ridge regression.
* `Real.isTheta_kernelRidge_risk`: the rates of kernel ridge regression.
* `Real.tendsto_randomFeatures_variance_atTop_of_interpolation`: at `p = n` with `ℓ > α` the
  variance tends to infinity.

The values `r = 1` and `r = 1 / 2` are excluded: there the bias has an additional logarithm, see
`Real.exists_sq_mul_tsum_signal_mem_Icc_one`. The random features rates need
`2 d₁ ≤ max n p`, which excludes the interpolation peak, see
`Real.sqrt_div_two_sub_one_le_of_interpolation`.

## References

* H. Cui, B. Loureiro, F. Krzakala and L. Zdeborová, *Generalization error rates in kernel
  regression: the crossover from the noiseless to noisy regime*, 2021 (kernel rates).
* L. Defilippis, B. Loureiro and T. Misiakiewicz, *Dimension-free deterministic equivalents and
  scaling laws for random feature regression*, 2024 (random features rates).
* B. Loureiro, *Statistical physics of two-layer neural networks*, habilitation thesis, 2025,
  Theorems 2.3.1 and 2.3.2.
-/

@[expose] public section

open Set Filter Asymptotics
open scoped Topology

namespace Real

/-- The degrees of freedom `∑ s_k / (s_k + ν)` of the spectrum `s_k = (k + 1) ^ (-α)`. -/
local notation "df₁[" α ", " ν "]" =>
  ∑' k : ℕ, ((k : ℝ) + 1) ^ (-α) / (((k : ℝ) + 1) ^ (-α) + ν)

/-- The second degrees of freedom `∑ (s_k / (s_k + ν))²`. -/
local notation "df₂[" α ", " ν "]" =>
  ∑' k : ℕ, (((k : ℝ) + 1) ^ (-α) / (((k : ℝ) + 1) ^ (-α) + ν)) ^ 2

/-- The target sum `ν² ∑ θ_k² / (s_k + ν)²` with `θ_k² = (k + 1) ^ (-(1 + 2 α r))`. -/
local notation "S[" α ", " r ", " ν "]" =>
  ν ^ 2 * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(1 + 2 * α * r)) / (((k : ℝ) + 1) ^ (-α) + ν) ^ 2

/-- The variance functional `Υ` of random features ridge regression. -/
local notation "Υ[" α ", " ν ", " n ", " p "]" =>
  p / n * ((df₁[α, ν] / p) ^ 2 + (1 - df₁[α, ν] / p) ^ 2 * (df₂[α, ν] / (p - df₂[α, ν])))

variable {α r ℓ q : ℝ}

/-- The degrees of freedom decrease with the regularisation. -/
private theorem degreesOfFreedom_rpow_antitone (hα : 1 < α) {ν ν' : ℝ} (hν : 0 < ν)
    (h : ν ≤ ν') : df₁[α, ν'] ≤ df₁[α, ν] := by
  have hs : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-α) := by
    simpa using (summable_nat_add_iff 1).2 (summable_nat_rpow.2 (by linarith : -α < -1))
  have hsum : ∀ μ, 0 < μ → Summable fun k : ℕ =>
      ((k : ℝ) + 1) ^ (-α) / (((k : ℝ) + 1) ^ (-α) + μ) := fun μ hμ => by
    refine .of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hs.div_const μ)
    exact div_le_div_of_nonneg_left (by positivity) hμ (le_add_of_nonneg_left (by positivity))
  refine (hsum ν' (hν.trans_le h)).tsum_le_tsum (fun k => ?_) (hsum ν hν)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)

/-- The target sum away from the saturation point `r = 1`. -/
private theorem exists_tsum_signal_mem_Icc_of_ne_one (hα : 0 < α) (hr : 0 < r) (hr1 : r ≠ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ν ∈ Ioc (0 : ℝ) 1,
      S[α, r, ν] ∈ Icc (c * ν ^ (2 * min r 1)) (C * ν ^ (2 * min r 1)) := by
  rcases hr1.lt_or_gt with h | h
  · rw [min_eq_left h.le]
    exact exists_sq_mul_tsum_signal_mem_Icc_of_lt_one hα hr h
  · rw [min_eq_right h.le]
    simpa using exists_sq_mul_tsum_signal_mem_Icc_of_one_lt hα h

/-- The order of the target sum along a regularisation of order `n ^ (-x)`. -/
private theorem isTheta_tsum_signal (hα : 0 < α) (hr : 0 < r) (hr1 : r ≠ 1) {x : ℝ} {ν : ℕ → ℝ}
    (hν : ν =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-x))
    (h : ∀ᶠ n in atTop, ν n ∈ Ioc (0 : ℝ) 1) :
    (fun n => S[α, r, ν n]) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-x * (2 * min r 1)) := by
  obtain ⟨c, C, hc, -, hS⟩ := exists_tsum_signal_mem_Icc_of_ne_one hα hr hr1
  refine (isTheta_of_eventually_le_mul (g := fun n => ν n ^ (2 * min r 1)) (C := C) hc ?_).trans
    (IsTheta.natCast_rpow hν (h.mono fun n hn => hn.1.le) _)
  exact h.mono fun n hn => ⟨rpow_nonneg hn.1.le _, (hS _ hn).1, (hS _ hn).2⟩

/-- A regularisation of order `n ^ (-x)` with `x > 0` is eventually at most `1`. -/
private theorem eventually_mem_Ioc_of_isTheta {x : ℝ} (hx : 0 < x) {ν : ℕ → ℝ}
    (hν : ν =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-x)) (h : ∀ᶠ n in atTop, 0 < ν n) :
    ∀ᶠ n in atTop, ν n ∈ Ioc (0 : ℝ) 1 := by
  have : Tendsto ν atTop (𝓝 0) := hν.tendsto_zero_iff.2
    ((tendsto_rpow_neg_atTop hx).comp tendsto_natCast_atTop_atTop)
  exact h.and (this.eventually (ge_mem_nhds one_pos))

/-- The minimum of `n` and a sequence of order `n ^ q` has order `n ^ min 1 q`. -/
private theorem isTheta_min_natCast {p : ℕ → ℝ} {q : ℝ}
    (hp : p =Θ[atTop] fun n : ℕ => (n : ℝ) ^ q) (hp0 : ∀ᶠ n in atTop, 0 ≤ p n) :
    (fun n : ℕ => min (n : ℝ) (p n)) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ min 1 q := by
  have hn : ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ (n : ℝ) := .of_forall fun n => n.cast_nonneg
  refine ((isTheta_refl (fun n : ℕ => (n : ℝ)) atTop).min_of_nonneg hp hn hn hp0
    (.of_forall fun n => rpow_nonneg n.cast_nonneg _)).trans_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have := Monotone.map_min (f := fun x => (n : ℝ) ^ x) (a := 1) (b := q)
    fun x y hxy => rpow_le_rpow_of_exponent_le hn' hxy
  simpa using this.symm

/-- A regularisation satisfying `ν n ≤ 4 λ` whenever `2 d₁ ≤ m`, with `m → ∞` and
`λ / n ≤ C n ^ (-ℓ)`, is eventually at most `1`. -/
private theorem eventually_le_one_of_regularization (hα : 1 < α) (hℓ : 0 < ℓ) {C : ℝ}
    {lam m ν : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    (h : ∀ᶠ n : ℕ in atTop, 0 < ν n ∧ (2 * df₁[α, ν n] ≤ m n → ν n * n ≤ 4 * lam n))
    (hlam : ∀ᶠ n : ℕ in atTop, lam n / n ≤ C * (n : ℝ) ^ (-ℓ)) :
    ∀ᶠ n in atTop, ν n ≤ 1 := by
  obtain ⟨_, b, _, _, _, hd⟩ := exists_degreesOfFreedom_rpow_mem_Icc hα
  filter_upwards [h, hlam, hm.eventually_ge_atTop (2 * b),
    ((tendsto_rpow_atTop hℓ).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (4 * C),
    eventually_gt_atTop 0] with n hn h1 hmb hbig hn0
  by_contra hc
  have hd1 : df₁[α, ν n] ≤ b := by
    refine (degreesOfFreedom_rpow_antitone hα one_pos (not_le.1 hc).le).trans ?_
    simpa using (hd 1 ⟨one_pos, le_rfl⟩).1.2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h4 := (hn.2 (by linarith)).trans (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ hn').1 h1) (by norm_num : (0 : ℝ) ≤ 4))
  have h5 : (n : ℝ) ≤ 4 * (C * ((n : ℝ) ^ (-ℓ) * n)) :=
    (le_mul_of_one_le_left hn'.le (not_le.1 hc).le).trans (by rwa [← mul_assoc C])
  have h6 := mul_le_mul_of_nonneg_left h5 (rpow_nonneg hn'.le ℓ)
  rw [rpow_neg hn'.le] at h6
  have hx : (0 : ℝ) < (n : ℝ) ^ ℓ := rpow_pos_of_pos hn' _
  rw [show (n : ℝ) ^ ℓ * (4 * (C * (((n : ℝ) ^ ℓ)⁻¹ * n))) = 4 * C * n by field_simp] at h6
  exact absurd (le_of_mul_le_mul_right h6 hn') (not_le.2 hbig)

/-- **The order of the effective regularisation.** Let `λ = Θ(n ^ (1 - ℓ))` with `ℓ > 0` and
`m = Θ(n ^ e)` with `e > 0`, and let `ν_n > 0` satisfy `d₁ < m`, `m ≤ n`, `λ ≤ ν n`, and `ν n ≤ 4 λ`
if `2 d₁ ≤ m`. Then `ν_n = Θ(n ^ (-min ℓ (α e)))`. -/
theorem isTheta_rpow_of_regularization (hα : 1 < α) (hℓ : 0 < ℓ) {e : ℝ} (he : 0 < e)
    {lam m ν : ℕ → ℝ} (hlam : lam =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (1 - ℓ))
    (hm : m =Θ[atTop] fun n : ℕ => (n : ℝ) ^ e) (hlam0 : ∀ᶠ n in atTop, 0 ≤ lam n)
    (h : ∀ᶠ n : ℕ in atTop, 0 < ν n ∧ df₁[α, ν n] < m n ∧ lam n ≤ ν n * n ∧
      (2 * df₁[α, ν n] ≤ m n → ν n * n ≤ 4 * lam n)) :
    ν =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-min ℓ (α * e)) := by
  obtain ⟨a, b, ha, -, hb, hd⟩ := exists_degreesOfFreedom_rpow_mem_Icc hα
  have hnn : ∀ x : ℝ, ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ (n : ℝ) ^ x := fun x =>
    .of_forall fun n => rpow_nonneg n.cast_nonneg _
  have hm0 : ∀ᶠ n in atTop, 0 ≤ m n := h.mono fun n hn =>
    le_trans (tsum_nonneg fun k => by have := hn.1; positivity) hn.2.1.le
  have hlamn : (fun n => lam n / n) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-ℓ) := by
    have := IsTheta.natCast_rpow_mul (b := -1) hlam
      (isTheta_refl (fun n : ℕ => (n : ℝ) ^ (-1 : ℝ)) _)
    simpa only [rpow_neg_one, ← div_eq_mul_inv, show 1 - ℓ + -1 = -ℓ by ring] using this
  obtain ⟨c1, C1, hc1, hC1, h1⟩ := IsTheta.exists_eventually_le_mul hlamn
    (hlam0.mono fun n hn => div_nonneg hn n.cast_nonneg) (hnn _)
  obtain ⟨c2, C2, hc2, -, h2⟩ := IsTheta.exists_eventually_le_mul
    (IsTheta.natCast_rpow hm hm0 (-α))
    (hm0.mono fun n hn => rpow_nonneg hn _) (hnn _)
  have hmtop : Tendsto m atTop atTop := hm.symm.tendsto_norm_atTop_iff.1
    (tendsto_norm_atTop_atTop.comp ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop))
    |> fun h => (tendsto_congr' (hm0.mono fun n hn => norm_of_nonneg hn)).1 h
  have hsmall := eventually_le_one_of_regularization hα hℓ (m := m) (lam := lam) hmtop
    (h.mono fun n hn => ⟨hn.1, hn.2.2.2⟩) (h1.mono fun n hn => hn.2)
  refine isTheta_of_eventually_le_mul (c := min c1 (a ^ α * c2))
    (C := max (4 * C1) ((2 * b) ^ α * C2)) (lt_min hc1 (by positivity)) ?_
  filter_upwards [h, h1, h2, hsmall, eventually_ge_atTop 1] with n hn h1 h2 hs hn1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hbd := (hd (ν n) ⟨hn.1, hs⟩).1
  have hreg := regularization_mem_Icc (by linarith : 0 < α) ha (by linarith : (0 : ℝ) < n) hn.1
    (tsum_nonneg fun k => by have := hn.1; positivity) hn.2.1 hbd.1 hbd.2 hn.2.2.1 hn.2.2.2
  have hmax : (n : ℝ) ^ (-min ℓ (α * e)) = max ((n : ℝ) ^ (-ℓ)) ((n : ℝ) ^ (e * -α)) := by
    rw [show -min ℓ (α * e) = max (-ℓ) (e * -α) by rw [← max_neg_neg]; congr 1; ring]
    exact Monotone.map_max fun x y hxy => rpow_le_rpow_of_exponent_le hn' hxy
  have hx := rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (-ℓ)
  rw [hmax, mul_max_of_nonneg _ _ (lt_min hc1 (by positivity)).le,
    mul_max_of_nonneg _ _ (le_max_of_le_left (by positivity))]
  refine ⟨le_max_of_le_left hx, le_trans (max_le_max ?_ ?_) hreg.1,
    hreg.2.trans (max_le_max ?_ ?_)⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hx).trans h1.1
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (rpow_nonneg n.cast_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2.1 (by positivity)
  · rw [mul_div_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1.2 (by norm_num)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (rpow_nonneg n.cast_nonneg _))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2.2 (by positivity)

/-- **The effective regularisation of kernel ridge regression** is of the order `n ^ (-α t)`,
`t = min (ℓ / α) 1`. -/
theorem isTheta_kernelRidge_regularization (hα : 1 < α) (hℓ : 0 < ℓ) {lam ν : ℕ → ℝ}
    (hlam : lam =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (1 - ℓ))
    (hlam0 : ∀ᶠ n in atTop, 0 ≤ lam n)
    (h : ∀ᶠ n : ℕ in atTop, 0 < ν n ∧ df₁[α, ν n] < n ∧ lam n = ν n * (n - df₁[α, ν n])) :
    ν =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-(α * min (ℓ / α) 1)) := by
  have hα0 : 0 < α := by linarith
  rw [mul_min_of_nonneg _ _ hα0.le, mul_div_cancel₀ _ hα0.ne']
  refine isTheta_rpow_of_regularization hα hℓ one_pos (m := fun n => (n : ℝ)) hlam
    (by simp only [rpow_one]; exact isTheta_refl _ _) hlam0 (h.mono fun n hn => ?_)
  have h0 : 0 ≤ df₁[α, ν n] := tsum_nonneg fun k => by have := hn.1; positivity
  refine ⟨hn.1, hn.2.1, ?_, fun h2 => ?_⟩
  · rw [hn.2.2]; exact mul_le_mul_of_nonneg_left (by linarith) hn.1.le
  · have := mul_le_mul_of_nonneg_left (by linarith : (n : ℝ) / 2 ≤ n - df₁[α, ν n]) hn.1.le
    rw [← hn.2.2] at this
    linarith [mul_nonneg hn.1.le (Nat.cast_nonneg (α := ℝ) n)]

/-- The variance rate of kernel ridge regression, given the bounds on `d₁` and `d₂`. -/
private theorem isTheta_kernelRidge_variance (hα : 0 < α) {c C t : ℝ} (hc : 0 < c) {ν : ℕ → ℝ}
    (hν : ν =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-(α * t)))
    (hsmall : ∀ᶠ n in atTop, ν n ∈ Ioc (0 : ℝ) 1)
    (hf : ∀ᶠ n : ℕ in atTop, 0 < n ∧
      (c * ν n ^ (-α⁻¹) ≤ df₁[α, ν n] ∧ df₁[α, ν n] ≤ C * ν n ^ (-α⁻¹)) ∧
      (c * df₁[α, ν n] ≤ df₂[α, ν n] ∧ df₂[α, ν n] ≤ df₁[α, ν n]) ∧
      df₂[α, ν n] ≤ (1 - c) * n) :
    (fun n : ℕ => df₂[α, ν n] / ((n : ℝ) - df₂[α, ν n]))
      =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-(1 - t)) := by
  have hinv : (fun n : ℕ => ((n : ℝ))⁻¹) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-1 : ℝ) := by
    simp only [rpow_neg_one]; exact isTheta_refl _ _
  have h1 := IsTheta.natCast_rpow_mul (IsTheta.natCast_rpow hν
    (hsmall.mono fun n hn => hn.1.le) (-α⁻¹)) hinv
  rw [show -(α * t) * -α⁻¹ + -1 = -(1 - t) by field_simp; ring] at h1
  refine (isTheta_of_eventually_le_mul (c := c * c) (C := C / c) (by positivity) ?_).trans h1
  filter_upwards [hf, hsmall] with n ⟨hn0, hd, hd2, hgap⟩ hs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hx := rpow_nonneg hs.1.le (-α⁻¹)
  have h0 : 0 ≤ df₁[α, ν n] := (mul_nonneg hc.le hx).trans hd.1
  have h20 : 0 ≤ df₂[α, ν n] := (mul_nonneg hc.le h0).trans hd2.1
  have hden : c * n ≤ n - df₂[α, ν n] := by linarith
  refine ⟨mul_nonneg hx (inv_nonneg.2 hn'.le), ?_, ?_⟩
  · calc c * c * (ν n ^ (-α⁻¹) * (n : ℝ)⁻¹) = c * (c * ν n ^ (-α⁻¹)) / n := by ring
      _ ≤ df₂[α, ν n] / n := by
        gcongr; exact (mul_le_mul_of_nonneg_left hd.1 hc.le).trans hd2.1
      _ ≤ _ := div_le_div_of_nonneg_left h20 (lt_of_lt_of_le (by positivity) hden)
        (sub_le_self _ h20)
  · calc df₂[α, ν n] / (n - df₂[α, ν n]) ≤ C * ν n ^ (-α⁻¹) / (c * n) :=
        div_le_div₀ (h0.trans hd.2) (hd2.2.trans hd.2) (by positivity) hden
      _ = _ := by field_simp

/-- **Excess risk rates of kernel ridge regression** (Theorem 2.3.1 of the thesis, due to Cui,
Loureiro, Krzakala and Zdeborová, at `r ≠ 1`). Let `λ = Θ(n ^ (1 - ℓ))` and let `ν_n > 0` solve
`λ = ν (n - d₁)`. With `t = min (ℓ / α) 1`, the effective regularisation is `Θ(n ^ (-α t))`, the
variance `d₂ / (n - d₂)` is `Θ(n ^ (-(1 - t)))`, and the bias `ν² ⟨θ, (Σ + ν)⁻² θ⟩ / (1 - d₂ / n)`
is `Θ(n ^ (-2 α t min r 1))`. -/
theorem isTheta_kernelRidge_risk (hα : 1 < α) (hℓ : 0 < ℓ) (hr : 0 < r) (hr1 : r ≠ 1)
    {lam ν : ℕ → ℝ} (hlam : lam =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (1 - ℓ))
    (hlam0 : ∀ᶠ n in atTop, 0 ≤ lam n)
    (h : ∀ᶠ n : ℕ in atTop, 0 < ν n ∧ df₁[α, ν n] < n ∧ lam n = ν n * (n - df₁[α, ν n])) :
    (ν =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-(α * min (ℓ / α) 1))) ∧
      ((fun n : ℕ => df₂[α, ν n] / ((n : ℝ) - df₂[α, ν n]))
        =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-(1 - min (ℓ / α) 1))) ∧
      (fun n : ℕ => S[α, r, ν n] / (1 - df₂[α, ν n] / (n : ℝ)))
        =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-(2 * α * min (ℓ / α) 1 * min r 1)) := by
  set t := min (ℓ / α) 1
  have hα0 : 0 < α := by linarith
  have hν : ν =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-(α * t)) :=
    isTheta_kernelRidge_regularization hα hℓ hlam hlam0 h
  have htpos : 0 < t := lt_min (div_pos hℓ hα0) one_pos
  have hsmall := eventually_mem_Ioc_of_isTheta (mul_pos hα0 htpos) hν (h.mono fun n hn => hn.1)
  obtain ⟨c, C, hc, hc1, -, hd⟩ := exists_degreesOfFreedom_rpow_mem_Icc hα
  have hf : ∀ᶠ n : ℕ in atTop, 0 < n ∧
      (c * ν n ^ (-α⁻¹) ≤ df₁[α, ν n] ∧ df₁[α, ν n] ≤ C * ν n ^ (-α⁻¹)) ∧
      (c * df₁[α, ν n] ≤ df₂[α, ν n] ∧ df₂[α, ν n] ≤ df₁[α, ν n]) ∧
      df₂[α, ν n] ≤ (1 - c) * n := by
    filter_upwards [h, hsmall, eventually_gt_atTop 0] with n hn hs hn0
    have h2 := (hd (ν n) hs).2
    have h0 : 0 ≤ df₁[α, ν n] := tsum_nonneg fun k => by have := hn.1; positivity
    exact ⟨hn0, (hd (ν n) hs).1, ⟨h2.1, h2.2.trans (mul_le_of_le_one_left h0 (by linarith))⟩,
      h2.2.trans (mul_le_mul_of_nonneg_left hn.2.1.le (by linarith))⟩
  refine ⟨hν, isTheta_kernelRidge_variance hα0 hc hν hsmall hf, ?_⟩
  have hinv : (fun n : ℕ => (1 - df₂[α, ν n] / (n : ℝ))⁻¹) =Θ[atTop] fun _ => (1 : ℝ) := by
    refine isTheta_of_eventually_le_mul (C := c⁻¹) one_pos (hf.mono fun n ⟨hn0, _, h2, hgap⟩ => ?_)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hu : df₂[α, ν n] / (n : ℝ) ≤ 1 - c := by rwa [div_le_iff₀ hn']
    have hu0 : 0 ≤ df₂[α, ν n] / (n : ℝ) :=
      div_nonneg (tsum_nonneg fun k => sq_nonneg _) hn'.le
    rw [one_mul, mul_one]
    exact ⟨zero_le_one, (one_le_inv₀ (by linarith)).2 (by linarith), inv_anti₀ hc (by linarith)⟩
  have h1 := hinv.mul (isTheta_tsum_signal hα0 hr hr1 hν hsmall)
  simp only [one_mul] at h1
  rw [show -(α * t) * (2 * min r 1) = -(2 * α * t * min r 1) by ring] at h1
  simpa only [div_eq_inv_mul] using h1

/-- The variance rate, given the two-sided bounds on the factors. -/
private theorem isTheta_randomFeatures_variance (hα : 0 < α) {c C t : ℝ} (hc : 0 < c)
    {p ν : ℕ → ℝ} (hν : ν =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-(α * t)))
    (hsmall : ∀ᶠ n in atTop, ν n ∈ Ioc (0 : ℝ) 1) {V : ℕ → ℝ}
    (hf : ∀ᶠ n : ℕ in atTop, 0 < p n ∧
      (c * ν n ^ (-α⁻¹) ≤ df₁[α, ν n] ∧ df₁[α, ν n] ≤ C * ν n ^ (-α⁻¹)) ∧
      (1 - Υ[α, ν n, (n : ℝ), p n])⁻¹ ∈ Icc 1 (2 / c) ∧
      V n ∈ Icc (3 * c / 4 * (df₁[α, ν n] / n)) (2 / c * (df₁[α, ν n] / n)) ∧
      (df₁[α, ν n] - df₂[α, ν n]) / ν n / (p n - df₂[α, ν n]) ∈
        Icc (c * (df₁[α, ν n] / (ν n * p n))) (c⁻¹ * (df₁[α, ν n] / (ν n * p n)))) :
    V =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-(1 - t)) := by
  have hinv : (fun n : ℕ => ((n : ℝ))⁻¹) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-1 : ℝ) := by
    simp only [rpow_neg_one]; exact isTheta_refl _ _
  have h1 := IsTheta.natCast_rpow_mul (IsTheta.natCast_rpow hν
    (hsmall.mono fun n hn => hn.1.le) (-α⁻¹)) hinv
  rw [show -(α * t) * -α⁻¹ + -1 = -(1 - t) by field_simp; ring] at h1
  refine (isTheta_of_eventually_le_mul (c := 3 * c / 4 * c) (C := 2 / c * C) (by positivity)
    ?_).trans h1
  filter_upwards [hf, hsmall] with n ⟨_, hd, _, hV, _⟩ hs
  have hx := rpow_nonneg hs.1.le (-α⁻¹)
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  refine ⟨mul_nonneg hx hn, le_trans ?_ hV.1, hV.2.trans ?_⟩
  · rw [div_eq_mul_inv (df₁[α, ν n]), mul_assoc (3 * c / 4), ← mul_assoc c]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd.1 hn) (by positivity)
  · rw [div_eq_mul_inv (df₁[α, ν n]), mul_assoc (2 / c), ← mul_assoc C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd.2 hn) (by positivity)

/-- The order of `χ = ((d₁ - d₂) / ν) / (p - d₂)`, given its two-sided bounds. -/
private theorem isTheta_randomFeatures_chi (hα : 0 < α) {c C t : ℝ} (hc : 0 < c)
    {p ν χ d : ℕ → ℝ} (hν : ν =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-(α * t)))
    (hsmall : ∀ᶠ n in atTop, ν n ∈ Ioc (0 : ℝ) 1)
    (hp : p =Θ[atTop] fun n : ℕ => (n : ℝ) ^ q)
    (hf : ∀ᶠ n : ℕ in atTop, 0 < p n ∧ (c * ν n ^ (-α⁻¹) ≤ d n ∧ d n ≤ C * ν n ^ (-α⁻¹)) ∧
      χ n ∈ Icc (c * (d n / (ν n * p n))) (c⁻¹ * (d n / (ν n * p n)))) :
    χ =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (t * (1 + α) - q) := by
  have hpinv : (fun n => (p n)⁻¹) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-q) := by
    simp only [rpow_neg (Nat.cast_nonneg _)]; exact hp.inv
  have h1 := IsTheta.natCast_rpow_mul (IsTheta.natCast_rpow hν
    (hsmall.mono fun n hn => hn.1.le) (-α⁻¹ - 1)) hpinv
  rw [show -(α * t) * (-α⁻¹ - 1) + -q = t * (1 + α) - q by field_simp; ring] at h1
  refine (isTheta_of_eventually_le_mul (c := c * c) (C := c⁻¹ * C) (by positivity) ?_).trans h1
  filter_upwards [hf, hsmall] with n ⟨hp0, hd, hχ⟩ hs
  have hν0 := hs.1
  have hx := rpow_nonneg hν0.le (-α⁻¹ - 1)
  have e : ν n ^ (-α⁻¹ - 1) = ν n ^ (-α⁻¹) / ν n := rpow_sub_one hν0.ne' _
  have e' : ∀ k : ℝ, k * ν n ^ (-α⁻¹) / (ν n * p n) = k * (ν n ^ (-α⁻¹ - 1) * (p n)⁻¹) :=
    fun k => by rw [e]; field_simp
  refine ⟨mul_nonneg hx (inv_nonneg.2 hp0.le), le_trans ?_ hχ.1, hχ.2.trans ?_⟩
  · rw [mul_assoc, ← e']
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd.1 (by positivity)) hc.le
  · rw [mul_assoc, ← e']
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd.2 (by positivity))
      (inv_nonneg.2 hc.le)

/-- The bias rate, given the two-sided bounds on the factors. -/
private theorem isTheta_randomFeatures_bias (hα : 0 < α) (hr : 0 < r) (hr1 : r ≠ 1)
    (hr2 : r ≠ 1 / 2) {c C t : ℝ} (hc : 0 < c) {p ν V : ℕ → ℝ}
    (hν : ν =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-(α * t)))
    (hsmall : ∀ᶠ n in atTop, ν n ∈ Ioc (0 : ℝ) 1)
    (hp : p =Θ[atTop] fun n : ℕ => (n : ℝ) ^ q)
    (hf : ∀ᶠ n : ℕ in atTop, 0 < p n ∧
      (c * ν n ^ (-α⁻¹) ≤ df₁[α, ν n] ∧ df₁[α, ν n] ≤ C * ν n ^ (-α⁻¹)) ∧
      (1 - Υ[α, ν n, (n : ℝ), p n])⁻¹ ∈ Icc 1 (2 / c) ∧
      V n ∈ Icc (3 * c / 4 * (df₁[α, ν n] / n)) (2 / c * (df₁[α, ν n] / n)) ∧
      (df₁[α, ν n] - df₂[α, ν n]) / ν n / (p n - df₂[α, ν n]) ∈
        Icc (c * (df₁[α, ν n] / (ν n * p n))) (c⁻¹ * (df₁[α, ν n] / (ν n * p n)))) :
    (fun n : ℕ => (1 - Υ[α, ν n, (n : ℝ), p n])⁻¹ * (S[α, r, ν n] +
        (df₁[α, ν n] - df₂[α, ν n]) / ν n / (p n - df₂[α, ν n]) * S[α, r + 1 / 2, ν n]))
      =Θ[atTop] fun n : ℕ =>
        (n : ℝ) ^ (-min (2 * α * t * min r 1) ((2 * α * min r (1 / 2) - 1) * t + q)) := by
  have hr' : r + 1 / 2 ≠ 1 := fun h => hr2 (by linarith)
  have h1 : (fun n : ℕ => (1 - Υ[α, ν n, (n : ℝ), p n])⁻¹) =Θ[atTop] fun _ => (1 : ℝ) :=
    isTheta_of_eventually_le_mul (C := 2 / c) one_pos (hf.mono fun n hn =>
      ⟨zero_le_one, by simpa using hn.2.2.1.1, by simpa using hn.2.2.1.2⟩)
  have hS := isTheta_tsum_signal hα hr hr1 hν hsmall
  have hS' := isTheta_tsum_signal hα (by linarith : 0 < r + 1 / 2) hr' hν hsmall
  have hχ := isTheta_randomFeatures_chi hα hc hν hsmall hp
    (hf.mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2.2.2⟩)
  have hS0 : ∀ r' : ℝ, ∀ᶠ n in atTop, 0 ≤ S[α, r', ν n] := fun r' => hsmall.mono fun n hn =>
    mul_nonneg (sq_nonneg _) (tsum_nonneg fun k => by have := hn.1; positivity)
  have hnn : ∀ x : ℝ, ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ (n : ℝ) ^ x := fun x =>
    .of_forall fun n => rpow_nonneg n.cast_nonneg _
  have hχ0 : ∀ᶠ n in atTop, 0 ≤ (df₁[α, ν n] - df₂[α, ν n]) / ν n / (p n - df₂[α, ν n]) := by
    filter_upwards [hf, hsmall] with n ⟨hp0, hd, _, _, hχ⟩ hs
    have hd0 := (mul_nonneg hc.le (rpow_nonneg hs.1.le _)).trans hd.1
    exact le_trans (by have := hs.1; positivity) hχ.1
  have h2 := IsTheta.add_of_nonneg hS (hχ.mul hS') (hS0 r) (hnn _)
    ((hχ0.and (hS0 (r + 1 / 2))).mono fun n hn => mul_nonneg hn.1 hn.2)
    (.of_forall fun n => mul_nonneg (rpow_nonneg n.cast_nonneg _) (rpow_nonneg n.cast_nonneg _))
  have h3 : (fun n : ℕ => (n : ℝ) ^ (-(α * t) * (2 * min r 1)) +
      (n : ℝ) ^ (t * (1 + α) - q) * (n : ℝ) ^ (-(α * t) * (2 * min (r + 1 / 2) 1)))
      =Θ[atTop] fun n : ℕ =>
        (n : ℝ) ^ (-min (2 * α * t * min r 1) ((2 * α * min r (1 / 2) - 1) * t + q)) := by
    have e : min (r + 1 / 2) 1 = min r (1 / 2) + 1 / 2 := by
      rw [← min_add_add_right]; norm_num
    have h4 := isTheta_natCast_rpow_add (-(α * t) * (2 * min r 1))
      ((t * (1 + α) - q) + -(α * t) * (2 * min (r + 1 / 2) 1))
    rw [show max (-(α * t) * (2 * min r 1))
        ((t * (1 + α) - q) + -(α * t) * (2 * min (r + 1 / 2) 1)) =
        -min (2 * α * t * min r 1) ((2 * α * min r (1 / 2) - 1) * t + q) by
      rw [← max_neg_neg, e]; congr 1 <;> ring] at h4
    refine (EventuallyEq.isTheta ?_).trans h4
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [rpow_add (by exact_mod_cast hn : (0 : ℝ) < n) (t * (1 + α) - q)]
  simpa only [one_mul] using h1.mul (h2.trans h3)

/-- **The effective regularisation of random features ridge regression** is of the order
`n ^ (-α t)`, `t = min (ℓ / α) (min 1 q)`. -/
theorem isTheta_randomFeatures_regularization (hα : 1 < α) (hℓ : 0 < ℓ) (hq : 0 < q)
    {lam p ν : ℕ → ℝ} (hlam : lam =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (1 - ℓ))
    (hp : p =Θ[atTop] fun n : ℕ => (n : ℝ) ^ q)
    (h : ∀ᶠ n : ℕ in atTop, 0 < ν n ∧ df₁[α, ν n] < min (n : ℝ) (p n) ∧
      lam n = ν n * (n - df₁[α, ν n]) * (1 - df₁[α, ν n] / p n)) :
    ν =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-(α * min (ℓ / α) (min 1 q))) := by
  have hα0 : 0 < α := by linarith
  have h0 : ∀ᶠ n : ℕ in atTop, 0 ≤ df₁[α, ν n] ∧ 0 < p n := h.mono fun n hn => by
    have h0 : 0 ≤ df₁[α, ν n] := tsum_nonneg fun k => by have := hn.1; positivity
    exact ⟨h0, h0.trans_lt (hn.2.1.trans_le (min_le_right _ _))⟩
  rw [mul_min_of_nonneg _ _ hα0.le, mul_div_cancel₀ _ hα0.ne']
  refine isTheta_rpow_of_regularization hα hℓ (lt_min one_pos hq)
    (m := fun n => min (n : ℝ) (p n)) hlam (isTheta_min_natCast hp (h0.mono fun n hn => hn.2.le))
    ?_ ?_
  · filter_upwards [h, h0] with n hn h0
    have h1 : df₁[α, ν n] / p n ≤ 1 :=
      (div_le_one h0.2).2 (hn.2.1.le.trans (min_le_right _ _))
    rw [hn.2.2]
    exact mul_nonneg (mul_nonneg hn.1.le (by linarith [hn.2.1.le.trans (min_le_left _ _)]))
      (by linarith)
  · filter_upwards [h, h0] with n hn h0
    have hb := randomFeatures_equation_bounds hn.1.le h0.1 hn.2.1 hn.2.2
    exact ⟨hn.1, hn.2.1, hb.1, hb.2⟩

/-- **Excess risk rates of random features ridge regression** (Theorem 2.3.2 of the thesis, due to
Defilippis, Loureiro and Misiakiewicz, at `r ∉ {1 / 2, 1}` and away from the interpolation peak).
Let `λ = Θ(n ^ (1 - ℓ))`, `p = Θ(n ^ q)`, and let `ν_n > 0` solve the random features equation
`λ = ν (n - d₁) (1 - d₁ / p)` with `d₁ < min n p` and `2 d₁ ≤ max n p`. With
`t = min (ℓ / α) (min 1 q)`, the variance `Υ / (1 - Υ)` is `Θ(n ^ (-(1 - t)))` and the bias
`ν² (⟨θ, (Σ + ν)⁻² θ⟩ + χ ⟨θ, Σ (Σ + ν)⁻² θ⟩) / (1 - Υ)` is `Θ(n ^ (-γ_B))` with
`γ_B = min (2 α t min r 1) ((2 α min r (1 / 2) - 1) t + q)`. -/
theorem isTheta_randomFeatures_risk (hα : 1 < α) (hℓ : 0 < ℓ) (hq : 0 < q) (hr : 0 < r)
    (hr1 : r ≠ 1) (hr2 : r ≠ 1 / 2) {lam p ν : ℕ → ℝ}
    (hlam : lam =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (1 - ℓ))
    (hp : p =Θ[atTop] fun n : ℕ => (n : ℝ) ^ q)
    (h : ∀ᶠ n : ℕ in atTop, 0 < ν n ∧ df₁[α, ν n] < min (n : ℝ) (p n) ∧
      lam n = ν n * (n - df₁[α, ν n]) * (1 - df₁[α, ν n] / p n) ∧
      2 * df₁[α, ν n] ≤ max (n : ℝ) (p n)) :
    ((fun n : ℕ => Υ[α, ν n, (n : ℝ), p n] / (1 - Υ[α, ν n, (n : ℝ), p n]))
        =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-(1 - min (ℓ / α) (min 1 q)))) ∧
      (fun n : ℕ => (1 - Υ[α, ν n, (n : ℝ), p n])⁻¹ * (S[α, r, ν n] +
          (df₁[α, ν n] - df₂[α, ν n]) / ν n / (p n - df₂[α, ν n]) * S[α, r + 1 / 2, ν n]))
        =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-min (2 * α * min (ℓ / α) (min 1 q) * min r 1)
          ((2 * α * min r (1 / 2) - 1) * min (ℓ / α) (min 1 q) + q)) := by
  set t := min (ℓ / α) (min 1 q)
  have hα0 : 0 < α := by linarith
  have htpos : 0 < t := lt_min (div_pos hℓ hα0) (lt_min one_pos hq)
  have hν : ν =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-(α * t)) :=
    isTheta_randomFeatures_regularization hα hℓ hq hlam hp
      (h.mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩)
  have hsmall := eventually_mem_Ioc_of_isTheta (mul_pos hα0 htpos) hν (h.mono fun n hn => hn.1)
  obtain ⟨c, C, hc, hc1, -, hd⟩ := exists_degreesOfFreedom_rpow_mem_Icc hα
  have hf : ∀ᶠ n : ℕ in atTop, 0 < p n ∧
      (c * ν n ^ (-α⁻¹) ≤ df₁[α, ν n] ∧ df₁[α, ν n] ≤ C * ν n ^ (-α⁻¹)) ∧
      (1 - Υ[α, ν n, (n : ℝ), p n])⁻¹ ∈ Icc 1 (2 / c) ∧
      Υ[α, ν n, (n : ℝ), p n] / (1 - Υ[α, ν n, (n : ℝ), p n]) ∈
        Icc (3 * c / 4 * (df₁[α, ν n] / n)) (2 / c * (df₁[α, ν n] / n)) ∧
      (df₁[α, ν n] - df₂[α, ν n]) / ν n / (p n - df₂[α, ν n]) ∈
        Icc (c * (df₁[α, ν n] / (ν n * p n))) (c⁻¹ * (df₁[α, ν n] / (ν n * p n))) := by
    filter_upwards [h, hsmall, eventually_gt_atTop 0] with n hn hs hn0
    have h0 : 0 ≤ df₁[α, ν n] := tsum_nonneg fun k => by have := hn.1; positivity
    have hdn := hd (ν n) hs
    have hn1 := hn.2.1.trans_le (min_le_left _ _)
    have hp1 := hn.2.1.trans_le (min_le_right _ _)
    exact ⟨h0.trans_lt hp1, hdn.1, randomFeatures_factors_mem_Icc (by exact_mod_cast hn0) hc hc1
      h0 hn1 hp1 hn.2.2.2 hdn.2.1 hdn.2.2 hn.1 rfl⟩
  exact ⟨isTheta_randomFeatures_variance hα0 hc hν hsmall hf,
    isTheta_randomFeatures_bias hα0 hr hr1 hr2 hc hν hsmall hp hf⟩

/-- **The variance diverges at the interpolation peak.** With `p = n` random features and
`λ = Θ(n ^ (1 - ℓ))`, `ℓ > α`, the variance `Υ / (1 - Υ)` tends to infinity. So the plateau which
Theorem 2.3.2 of the thesis asserts for `q ≥ 1` does not hold at `p = n`. -/
theorem tendsto_randomFeatures_variance_atTop_of_interpolation (hα : 1 < α) (hℓ : α < ℓ)
    {lam ν : ℕ → ℝ} (hlam : lam =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (1 - ℓ))
    (h : ∀ᶠ n : ℕ in atTop, 0 < ν n ∧ df₁[α, ν n] < n ∧
      lam n = ν n * (n - df₁[α, ν n]) * (1 - df₁[α, ν n] / n)) :
    Tendsto (fun n : ℕ => Υ[α, ν n, (n : ℝ), (n : ℝ)] / (1 - Υ[α, ν n, (n : ℝ), (n : ℝ)]))
      atTop atTop := by
  have hα0 : 0 < α := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hν : ν =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (-α) := by
    have := isTheta_randomFeatures_regularization (p := fun n => (n : ℝ)) hα hℓ0 one_pos hlam
      (by simp only [rpow_one]; exact isTheta_refl _ _)
      (h.mono fun n hn => ⟨hn.1, by rw [min_self]; exact hn.2.1, hn.2.2⟩)
    rwa [min_self, min_eq_right ((one_le_div hα0).2 hℓ.le), mul_one] at this
  have hlampos : ∀ᶠ n in atTop, 0 < lam n := by
    filter_upwards [h, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [hn.2.2]
    exact mul_pos (mul_pos hn.1 (sub_pos.2 hn.2.1)) (sub_pos.2 ((div_lt_one hn').2 hn.2.1))
  have hratio : Tendsto (fun n : ℕ => ν n * n / lam n) atTop atTop := by
    have hn1 : (fun n : ℕ => (n : ℝ)) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
      simp only [rpow_one]; exact isTheta_refl _ _
    have hinv : (fun n => (lam n)⁻¹) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (ℓ - 1) := by
      rw [show ℓ - 1 = -(1 - ℓ) by ring]
      simp only [rpow_neg (Nat.cast_nonneg _)]
      exact hlam.inv
    have h1 := (hν.natCast_rpow_mul hn1).natCast_rpow_mul hinv
    rw [show -α + 1 + (ℓ - 1) = ℓ - α by ring] at h1
    simp only [← div_eq_mul_inv] at h1
    have h2 : Tendsto (fun n : ℕ => ‖(n : ℝ) ^ (ℓ - α)‖) atTop atTop :=
      tendsto_norm_atTop_atTop.comp
        ((tendsto_rpow_atTop (sub_pos.2 hℓ)).comp tendsto_natCast_atTop_atTop)
    refine (tendsto_congr' ?_).1 (h1.symm.tendsto_norm_atTop_iff.1 h2)
    filter_upwards [h, hlampos] with n hn hl
    exact norm_of_nonneg (div_nonneg (mul_nonneg hn.1.le n.cast_nonneg) hl.le)
  obtain ⟨c, C, hc, hc1, -, hd⟩ := exists_degreesOfFreedom_rpow_mem_Icc hα
  have hsmall := eventually_mem_Ioc_of_isTheta hα0 hν (h.mono fun n hn => hn.1)
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right _ (-1)
    ((tendsto_sqrt_atTop.comp hratio).atTop_div_const two_pos))
  filter_upwards [h, hsmall, eventually_gt_atTop 0] with n hn hs hn0
  have h2 := (hd (ν n) hs).2
  have h0 : 0 ≤ df₁[α, ν n] := tsum_nonneg fun k => by have := hn.1; positivity
  exact sqrt_div_two_sub_one_le_of_interpolation (by exact_mod_cast hn0) hc.le hc1 h0 hn.2.1 h2.1
    h2.2 hn.1 hn.2.2 rfl

end Real
