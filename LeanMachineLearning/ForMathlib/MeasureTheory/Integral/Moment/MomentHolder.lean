/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedHolder
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Hölder bounds for products with powers

Integrability of `Y ^ m` and `X * Y ^ m` from `L^p` membership, and Hölder-type moment bounds:

* `MeasureTheory.MemLp.integrable_pow`: `Y ∈ L^m` gives `Y ^ m ∈ L¹` on a finite measure.
* `MeasureTheory.MemLp.integrable_mul_pow`: `X ∈ L²`, `Y ∈ L^{2m}` give `X * Y ^ m ∈ L¹`.
* `MeasureTheory.abs_integral_mul_pow_le_rpow_inv_mul_rpow_div`: for `m < k`,
  `|𝔼 Q V^m| ≤ (𝔼 |Q|^k)^{1/k} (𝔼 |V|^k)^{m/k}`.
* `MeasureTheory.abs_integral_mul_pow_le_rpow_mul_rpow`:
  `|𝔼 f g|^k ≤ (𝔼 f^{2k})^{1/2} (𝔼 g^{2k})^{1/2}`.
* `MeasureTheory.rpow_inv_integral_abs_integral_mul_pow_le`: for random probability measures
  `ν ω`, `(𝔼 |∫ A B dν|^k)^{1/k} ≤ (𝔼 ∫ A^{2k} dν)^{1/(2k)} (𝔼 ∫ B^{2k} dν)^{1/(2k)}`.
* `MeasureTheory.abs_integral_integral_mul_mul_pow_le`: the two bounds together, for bounded `A`
  and `B`.
* `MeasureTheory.one_le_integral_abs_pow_of_integral_sq_eq_one`: a variable with second moment one
  has absolute moments of all orders `p ≥ 2` at least one.
* `MeasureTheory.integral_sq_mul_integral_rpow_sub_two_le`: `𝔼 f ^ 2 𝔼 f ^ (p - 2) ≤ 𝔼 f ^ p`.

These are the Hölder steps of Talagrand, *Spin Glasses* Vol. I, proof of Theorem 2.5.3,
Eq. (2.109). The first two bounds need only the moments that appear on the right-hand sides, not
boundedness.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A real `L^m` function has integrable `m`-th power on a finite measure (also for `m = 0`). -/
theorem MemLp.integrable_pow [IsFiniteMeasure P] {Y : Ω → ℝ} {m : ℕ} (hY : MemLp Y m P) :
    Integrable (fun ω => Y ω ^ m) P :=
  (by simpa only [Real.norm_eq_abs] using hY.integrable_norm_pow' :
    Integrable (fun ω => |Y ω| ^ m) P).mono' (hY.aestronglyMeasurable.pow m)
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_pow])

/-- `X ∈ L²` and `Y ∈ L^{2m}` give `X * Y ^ m ∈ L¹` on a finite measure (Cauchy–Schwarz). -/
theorem MemLp.integrable_mul_pow [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (m : ℕ)
    (hY : MemLp Y (2 * m : ℕ) P) : Integrable (fun ω => X ω * Y ω ^ m) P := by
  rcases m with _ | m
  · simpa using hX.integrable one_le_two
  · have hY' : MemLp Y (2 * ((m + 1 : ℕ) : ℝ≥0∞)) P := by simpa using hY
    have hpow := hY'.norm_rpow_div (q := (m + 1 : ℕ)) (Or.inr (by simp)) (by simp)
    rw [ENNReal.mul_div_cancel_right (by simp) (by simp)] at hpow
    simp only [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast] at hpow
    have hYm : MemLp (fun ω => Y ω ^ (m + 1)) 2 P :=
      hpow.mono' (hY'.aestronglyMeasurable.pow _) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow])
    exact hX.integrable_mul hYm

/-- **Hölder with a power.** For a probability measure, `m < k`, and `|Q|^k`, `|V|^k`
integrable, `|𝔼 Q V^m| ≤ (𝔼 |Q|^k)^{1/k} (𝔼 |V|^k)^{m/k}`.  No boundedness of `Q` is needed. -/
theorem abs_integral_mul_pow_le_rpow_inv_mul_rpow_div [IsProbabilityMeasure P] {Q V : Ω → ℝ}
    (hQ_m : AEStronglyMeasurable Q P) (hV_m : AEStronglyMeasurable V P) {k m : ℕ} (hmk : m < k)
    (hQk : Integrable (fun ω => |Q ω| ^ k) P) (hVk : Integrable (fun ω => |V ω| ^ k) P) :
    |∫ ω, Q ω * V ω ^ m ∂P| ≤
      (∫ ω, |Q ω| ^ k ∂P) ^ (1 / (k : ℝ)) *
        (∫ ω, |V ω| ^ k ∂P) ^ ((m : ℝ) / (k : ℝ)) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hmk' : (m : ℝ) + 1 ≤ k := by exact_mod_cast hmk
  -- Hölder with the weights `1/k`, `m/k` and `(k - m - 1)/k` for `|Q|^k`, `|V|^k` and `1`
  have h := ENNReal.lintegral_mul_prod_norm_pow_le (μ := P) Finset.univ
    (g := fun ω => ‖Q ω‖ₑ ^ k) (f := ![fun ω => ‖V ω‖ₑ ^ k, fun _ => 1])
    (p := ![(m : ℝ) / k, (k - m - 1) / k]) (hQ_m.eNorm.pow_const k)
    (by simpa [Fin.forall_fin_two] using hV_m.eNorm.pow_const k) (1 / k)
    (by simp; field_simp; ring) (by positivity)
    (by simpa [Fin.forall_fin_two] using
      ⟨by positivity, div_nonneg (by linarith) hk.le⟩)
  have hroot (x : ℝ≥0∞) (j : ℕ) : (x ^ k) ^ ((j : ℝ) / k) = x ^ j := by
    rw [← ENNReal.rpow_natCast x k, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hk.ne',
      ENNReal.rpow_natCast]
  have hroot1 (x : ℝ≥0∞) : (x ^ k) ^ (1 / (k : ℝ)) = x := by simpa using hroot x 1
  have hof {f : Ω → ℝ} (hf : Integrable (fun ω => |f ω| ^ k) P) :
      ∫⁻ ω, ‖f ω‖ₑ ^ k ∂P = ENNReal.ofReal (∫ ω, |f ω| ^ k ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun ω => by positivity)]
    simp only [ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ENNReal.one_rpow,
    mul_one, hroot, hroot1, lintegral_one, measure_univ, hof hQk, hof hVk] at h
  have hQ0 : 0 ≤ ∫ ω, |Q ω| ^ k ∂P := integral_nonneg fun _ => by positivity
  have hV0 : 0 ≤ ∫ ω, |V ω| ^ k ∂P := integral_nonneg fun _ => by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hQ0 (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hV0 (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((Eq.trans_le ?_
    (eNorm_integral_le_lintegral_eNorm (μ := P) fun ω => Q ω * V ω ^ m)).trans (Eq.trans_le ?_ h))
  · exact (Real.eNorm_eq_ofReal_abs _).symm
  · simp only [eNorm_mul, eNorm_pow]

/-- **Hölder for a product, `k`-th power.** For a probability measure and `f, g ∈ L^{2k}`,
`|∫ f g|^k ≤ (∫ f^{2k})^{1/2} (∫ g^{2k})^{1/2}`. -/
theorem abs_integral_mul_pow_le_rpow_mul_rpow {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    [IsProbabilityMeasure ν] {f g : Z → ℝ} {k : ℕ} (hk : 1 ≤ k) (hf : MemLp f (2 * k : ℕ) ν)
    (hg : MemLp g (2 * k : ℕ) ν) :
    |∫ z, f z * g z ∂ν| ^ k ≤
      (∫ z, f z ^ (2 * k) ∂ν) ^ (1 / (2 : ℝ)) * (∫ z, g z ^ (2 * k) ∂ν) ^ (1 / (2 : ℝ)) := by
  have habs (x : ℝ) : |x| ^ (2 * k) = x ^ (2 * k) := (even_two_mul k).pow_abs x
  have h := abs_integral_mul_pow_le_rpow_inv_mul_rpow_div (m := 1) (k := 2 * k)
    hf.aestronglyMeasurable hg.aestronglyMeasurable (by omega) hf.integrable_norm_pow'
    hg.integrable_norm_pow'
  simp only [pow_one, habs, Nat.cast_one] at h
  have h0 (f : Z → ℝ) : 0 ≤ ∫ z, f z ^ (2 * k) ∂ν :=
    integral_nonneg fun _ => (even_two_mul k).pow_nonneg _
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hroot {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / ((2 * k : ℕ) : ℝ))) ^ k = x ^ (1 / (2 : ℝ)) := by
    rw [← Real.rpow_mul_natCast hx]
    congr 1
    push_cast
    field_simp
  simpa only [mul_pow, hroot (h0 _)] using pow_le_pow_left₀ (abs_nonneg _) h k

/-- **Cauchy–Schwarz and Jensen for a random average.** For probability measures `ν ω` and
`A ω, B ω ∈ L^{2k}(ν ω)` with integrable inner moments,
`(𝔼 |∫ A B dν|^k)^{1/k} ≤ (𝔼 ∫ A^{2k} dν)^{1/(2k)} (𝔼 ∫ B^{2k} dν)^{1/(2k)}`.
The outer measure `P` is arbitrary and no boundedness is needed. -/
theorem rpow_inv_integral_abs_integral_mul_pow_le {Z : Type*} [MeasurableSpace Z]
    {ν : Ω → Measure Z} [∀ ω, IsProbabilityMeasure (ν ω)] {A B : Ω → Z → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hA : ∀ ω, MemLp (A ω) (2 * k : ℕ) (ν ω)) (hB : ∀ ω, MemLp (B ω) (2 * k : ℕ) (ν ω))
    (hQ_m : AEStronglyMeasurable (fun ω => ∫ z, A ω z * B ω z ∂ν ω) P)
    (hA2k_P : Integrable (fun ω => ∫ z, A ω z ^ (2 * k) ∂ν ω) P)
    (hB2k_P : Integrable (fun ω => ∫ z, B ω z ^ (2 * k) ∂ν ω) P) :
    (∫ ω, |∫ z, A ω z * B ω z ∂ν ω| ^ k ∂P) ^ (1 / (k : ℝ)) ≤
      (∫ ω, ∫ z, A ω z ^ (2 * k) ∂ν ω ∂P) ^ (1 / (2 * (k : ℝ))) *
        (∫ ω, ∫ z, B ω z ^ (2 * k) ∂ν ω ∂P) ^ (1 / (2 * (k : ℝ))) := by
  have hpt_ω ω := abs_integral_mul_pow_le_rpow_mul_rpow hk (hA ω) (hB ω)
  have hA2k_0 (ω : Ω) : 0 ≤ ∫ z, A ω z ^ (2 * k) ∂ν ω :=
    integral_nonneg fun _ => Even.pow_nonneg ⟨k, by ring⟩ _
  have hB2k_0 (ω : Ω) : 0 ≤ ∫ z, B ω z ^ (2 * k) ∂ν ω :=
    integral_nonneg fun _ => Even.pow_nonneg ⟨k, by ring⟩ _
  have hLA : MemLp (fun ω => (∫ z, A ω z ^ (2 * k) ∂ν ω) ^ (1 / (2 : ℝ))) (ENNReal.ofReal 2) P :=
    memLp_rpow_inv_of_integrable zero_lt_two hA2k_0 hA2k_P
  have hLB : MemLp (fun ω => (∫ z, B ω z ^ (2 * k) ∂ν ω) ^ (1 / (2 : ℝ))) (ENNReal.ofReal 2) P :=
    memLp_rpow_inv_of_integrable zero_lt_two hB2k_0 hB2k_P
  have hLP_prod : Integrable
      (fun ω => (∫ z, A ω z ^ (2 * k) ∂ν ω) ^ (1 / (2 : ℝ)) *
        (∫ z, B ω z ^ (2 * k) ∂ν ω) ^ (1 / (2 : ℝ))) P := by
    have hLA2 : MemLp (fun ω => (∫ z, A ω z ^ (2 * k) ∂ν ω) ^ (1 / (2 : ℝ))) 2 P := by
      simpa using hLA
    have hLB2 : MemLp (fun ω => (∫ z, B ω z ^ (2 * k) ∂ν ω) ^ (1 / (2 : ℝ))) 2 P := by
      simpa using hLB
    exact hLA2.integrable_mul hLB2
  have hQk_int : Integrable (fun ω => |∫ z, A ω z * B ω z ∂ν ω| ^ k) P :=
    hLP_prod.mono' (hQ_m.norm.pow k) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt_ω ω)
  have hP_cs : ∫ ω, |∫ z, A ω z * B ω z ∂ν ω| ^ k ∂P ≤
      (∫ ω, ∫ z, A ω z ^ (2 * k) ∂ν ω ∂P) ^ (1 / (2 : ℝ)) *
        (∫ ω, ∫ z, B ω z ^ (2 * k) ∂ν ω ∂P) ^ (1 / (2 : ℝ)) := by
    refine (integral_mono hQk_int hLP_prod hpt_ω).trans ?_
    refine (integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all _ fun ω => Real.rpow_nonneg (hA2k_0 ω) _)
      (ae_of_all _ fun ω => Real.rpow_nonneg (hB2k_0 ω) _) hLA hLB).trans_eq ?_
    congr 2 <;> refine integral_congr_ae (ae_of_all _ fun ω => ?_) <;> dsimp only
    · rw [← Real.rpow_mul (hA2k_0 ω), one_div_mul_cancel two_ne_zero, Real.rpow_one]
    · rw [← Real.rpow_mul (hB2k_0 ω), one_div_mul_cancel two_ne_zero, Real.rpow_one]
  have hIA0 : 0 ≤ ∫ ω, ∫ z, A ω z ^ (2 * k) ∂ν ω ∂P := integral_nonneg hA2k_0
  have hIB0 : 0 ≤ ∫ ω, ∫ z, B ω z ^ (2 * k) ∂ν ω ∂P := integral_nonneg hB2k_0
  calc (∫ ω, |∫ z, A ω z * B ω z ∂ν ω| ^ k ∂P) ^ (1 / (k : ℝ))
      ≤ ((∫ ω, ∫ z, A ω z ^ (2 * k) ∂ν ω ∂P) ^ (1 / (2 : ℝ)) *
          (∫ ω, ∫ z, B ω z ^ (2 * k) ∂ν ω ∂P) ^ (1 / (2 : ℝ))) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hP_cs (by positivity)
    _ = (∫ ω, ∫ z, A ω z ^ (2 * k) ∂ν ω ∂P) ^ (1 / (2 * (k : ℝ))) *
          (∫ ω, ∫ z, B ω z ^ (2 * k) ∂ν ω ∂P) ^ (1 / (2 * (k : ℝ))) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hIA0 _) (Real.rpow_nonneg hIB0 _),
          ← Real.rpow_mul hIA0, ← Real.rpow_mul hIB0]
        congr 2 <;> field_simp

/-- **A random average of a product against a power.** For random probability measures `ν ω`,
bounded `A` and `B`, and `m < k`,
`|𝔼 (∫ A B dν) V^m| ≤ (𝔼 ∫ A^{2k} dν)^{1/(2k)} (𝔼 ∫ B^{2k} dν)^{1/(2k)} (𝔼 |V|^k)^{m/k}`. -/
theorem abs_integral_integral_mul_mul_pow_le [IsProbabilityMeasure P] {Z : Type*}
    [MeasurableSpace Z] {ν : Ω → Measure Z} [∀ ω, IsProbabilityMeasure (ν ω)] {A B : Ω → Z → ℝ}
    {V : Ω → ℝ} {a b : ℝ} {k m : ℕ} (hmk : m < k) (hA : ∀ ω, AEStronglyMeasurable (A ω) (ν ω))
    (hB : ∀ ω, AEStronglyMeasurable (B ω) (ν ω)) (hAb : ∀ ω z, |A ω z| ≤ a)
    (hBb : ∀ ω z, |B ω z| ≤ b)
    (hQ_m : AEStronglyMeasurable (fun ω => ∫ z, A ω z * B ω z ∂ν ω) P)
    (hA2k_P : Integrable (fun ω => ∫ z, A ω z ^ (2 * k) ∂ν ω) P)
    (hB2k_P : Integrable (fun ω => ∫ z, B ω z ^ (2 * k) ∂ν ω) P)
    (hV_m : AEStronglyMeasurable V P) (hVk : Integrable (fun ω => |V ω| ^ k) P) :
    |∫ ω, (∫ z, A ω z * B ω z ∂ν ω) * V ω ^ m ∂P| ≤
      (∫ ω, ∫ z, A ω z ^ (2 * k) ∂ν ω ∂P) ^ (1 / (2 * (k : ℝ))) *
        (∫ ω, ∫ z, B ω z ^ (2 * k) ∂ν ω ∂P) ^ (1 / (2 * (k : ℝ))) *
          (∫ ω, |V ω| ^ k ∂P) ^ ((m : ℝ) / (k : ℝ)) := by
  have hQ ω : |∫ z, A ω z * B ω z ∂ν ω| ≤ a * b := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν ω) (f := fun z => A ω z * B ω z)
      (ae_of_all _ fun z => abs_mul_le_mul_of_abs_le (hAb ω z) (hBb ω z))
  refine (abs_integral_mul_pow_le_rpow_inv_mul_rpow_div hQ_m hV_m hmk
    (Integrable.of_bound (hQ_m.norm.pow k) ((a * b) ^ k) (ae_of_all _ fun ω => ?_)) hVk).trans
    (mul_le_mul_of_nonneg_right (rpow_inv_integral_abs_integral_mul_pow_le (by omega)
      (fun ω => .of_bound (hA ω) a (ae_of_all _ (hAb ω)))
      (fun ω => .of_bound (hB ω) b (ae_of_all _ (hBb ω))) hQ_m hA2k_P hB2k_P)
      (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _))
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hQ ω) k

/-- **A product against the average of the powers.**  For `n = |ι| ≥ 1` real functions whose
`n`-th powers are integrable, `|∫ ∏ i, F i| ≤ (∑ i, ∫ |F i|^n) / n` (the arithmetic-geometric
mean inequality under the integral). -/
theorem abs_integral_prod_le_sum_integral_pow_div {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι] [Nonempty ι] (F : ι → Ω → ℝ)
    (hF : ∀ i, Integrable (fun ω => |F i ω| ^ Fintype.card ι) μ) :
    |∫ ω, ∏ i, F i ω ∂μ| ≤ (∑ i, ∫ ω, |F i ω| ^ Fintype.card ι ∂μ) / Fintype.card ι := by
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_finsetSum _ fun i _ => hF i, ← integral_div]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _)
    ((integrable_finsetSum _ fun i _ => hF i).div_const _) (ae_of_all _ fun ω => ?_)
  change |∏ i, F i ω| ≤ (∑ i, |F i ω| ^ Fintype.card ι) / Fintype.card ι
  rw [Finset.abs_prod]
  simpa using prod_abs_le_sum_pow_div_card Finset.univ Finset.univ_nonempty (fun i => F i ω)

/-- If the second moment of a real variable is one, then its absolute moments of the orders `p ≥ 2`
are at least one, by Lyapunov's inequality. -/
theorem one_le_integral_abs_pow_of_integral_sq_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hX : Integrable (fun ω => |X ω| ^ p) P) (h2 : ∫ ω, X ω ^ 2 ∂P = 1) :
    1 ≤ ∫ ω, |X ω| ^ p ∂P := by
  have h := (integral_rpow_le_integral_rpow_rpow (f := fun ω => |X ω|) (p := 2) (q := p)
    zero_le_two (by exact_mod_cast hp) (ae_of_all P fun _ => abs_nonneg _)
    (by simpa only [Real.rpow_natCast] using hX)).2
  simp only [Real.rpow_natCast, Real.rpow_ofNat, sq_abs, h2] at h
  by_contra! hlt
  exact h.not_gt (Real.rpow_lt_one (integral_nonneg fun _ => by positivity) hlt (by positivity))

/-- **The moments of the orders `2` and `p - 2`** of a nonnegative function: their product is at
most the moment of the order `p`, for `p ≥ 2` and a probability measure. -/
theorem integral_sq_mul_integral_rpow_sub_two_le {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] {f : X → ℝ} {p : ℝ} (hp : 2 ≤ p) (hf0 : ∀ x, 0 ≤ f x)
    (hf : Integrable (fun x => f x ^ p) P) :
    (∫ x, f x ^ 2 ∂P) * ∫ x, f x ^ (p - 2) ∂P ≤ ∫ x, f x ^ p ∂P := by
  have h1 := (integral_rpow_le_integral_rpow_rpow zero_le_two hp (.of_forall hf0) hf).2
  have h2 := (integral_rpow_le_integral_rpow_rpow (sub_nonneg.2 hp) (by linarith)
    (.of_forall hf0) hf).2
  simp only [Real.rpow_two] at h1
  have h0 : 0 ≤ ∫ x, f x ^ p ∂P := integral_nonneg fun x => Real.rpow_nonneg (hf0 x) p
  refine (mul_le_mul h1 h2 (integral_nonneg fun x => Real.rpow_nonneg (hf0 x) _)
    (Real.rpow_nonneg h0 _)).trans_eq ?_
  have e : 2 / p + (p - 2) / p = 1 := by
    field_simp
    ring
  rw [← Real.rpow_add_of_nonneg h0 (by positivity) (div_nonneg (by linarith) (by linarith)), e,
    Real.rpow_one]

end MeasureTheory
