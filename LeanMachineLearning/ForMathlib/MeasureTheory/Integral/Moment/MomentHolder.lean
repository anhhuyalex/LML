/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedHolder
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates

/-!
# Hölder bounds for products with powers

Integrability of `Y ^ m` and `X * Y ^ m` from `L^p` membership, and Hölder-type moment bounds:

* `MeasureTheory.MemLp.integrable_pow`: `Y ∈ L^m` gives `Y ^ m ∈ L¹` on a finite measure.
* `MeasureTheory.MemLp.integrable_mul_pow`: `X ∈ L²`, `Y ∈ L^{2m}` give `X * Y ^ m ∈ L¹`.
* `MeasureTheory.abs_integral_mul_pow_le_rpow_inv_mul_rpow_div`: for `m < k`,
  `|𝔼 Q V^m| ≤ (𝔼 |Q|^k)^{1/k} (𝔼 |V|^k)^{m/k}`.
* `MeasureTheory.rpow_inv_integral_abs_integral_mul_pow_le`: for random probability measures
  `ν ω`, `(𝔼 |∫ A B dν|^k)^{1/k} ≤ (𝔼 ∫ A^{2k} dν)^{1/(2k)} (𝔼 ∫ B^{2k} dν)^{1/(2k)}`.
* `MeasureTheory.abs_integral_integral_mul_mul_pow_le`: the two bounds together, for bounded `A`
  and `B`.

These are the Hölder steps of Talagrand, *Spin Glasses* Vol. I, proof of Theorem 2.5.3,
Eq. (2.109).  The first two bounds need only the moments that appear on the right-hand sides, not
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
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hQmem : MemLp Q k P := by
    refine (integrable_norm_rpow_iff hQ_m (by simp; omega) (by simp)).mp ?_
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs] using hQk
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [pow_zero, mul_one, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    have hQ1_int : Integrable (fun ω => |Q ω|) P :=
      (hQmem.integrable (by exact_mod_cast hk1)).abs
    have hjen : (∫ ω, |Q ω| ∂P) ^ k ≤ ∫ ω, |Q ω| ^ k ∂P :=
      (convexOn_pow k).map_integral_le (continuous_pow k).continuousOn isClosed_Ici
        (ae_of_all _ fun ω => (abs_nonneg (Q ω) : |Q ω| ∈ Ici (0 : ℝ))) hQ1_int hQk
    have hI0 : 0 ≤ ∫ ω, |Q ω| ∂P := integral_nonneg fun _ => abs_nonneg _
    calc |∫ ω, Q ω ∂P| ≤ ∫ ω, |Q ω| ∂P := abs_integral_le_integral_abs
      _ = ((∫ ω, |Q ω| ∂P) ^ k) ^ (1 / (k : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hI0, mul_one_div_cancel hk_pos.ne',
            Real.rpow_one]
      _ ≤ (∫ ω, |Q ω| ^ k ∂P) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg hI0 k) hjen (by positivity)
  · let r : ℕ := k - m
    have hr1 : 1 ≤ r := by omega
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 hr1
    have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.2 hm_pos
    have hr_eq : (r : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hmk.le
    let p : ℝ := (k : ℝ) / (r : ℝ)
    let q_exp : ℝ := (k : ℝ) / (m : ℝ)
    have hp1 : 1 < p := (one_lt_div hr_pos).2 (by rw [hr_eq]; linarith)
    have hpq : p.HolderConjugate q_exp := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp1, ?_⟩
      dsimp only [p, q_exp]
      rw [inv_div, inv_div, hr_eq]
      field_simp; ring
    have hLQ : MemLp Q (ENNReal.ofReal p) P := by
      refine hQmem.mono_exponent ?_
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [p]
      rw [div_le_iff₀ hr_pos]
      nlinarith [(by exact_mod_cast hr1 : (1 : ℝ) ≤ r)]
    have hLVm : MemLp (fun ω => |V ω| ^ m) (ENNReal.ofReal q_exp) P := by
      have hm_vm : AEStronglyMeasurable (fun ω => |V ω| ^ m) P := hV_m.norm.pow m
      refine (integrable_norm_rpow_iff hm_vm (by positivity) ENNReal.ofReal_ne_top).mp ?_
      rw [ENNReal.toReal_ofReal hpq.symm.pos.le]
      refine hVk.congr (ae_of_all _ fun ω => ?_)
      dsimp only
      rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast (|V ω|) m,
        ← Real.rpow_mul (abs_nonneg _)]
      have hmq : (m : ℝ) * q_exp = (k : ℝ) := by dsimp only [q_exp]; field_simp
      rw [hmq, Real.rpow_natCast]
    have hhold := integral_mul_norm_le_Lp_mul_Lq hpq hLQ hLVm
    have h1 : |∫ ω, Q ω * V ω ^ m ∂P| ≤
        (∫ ω, |Q ω| ^ p ∂P) ^ (1 / p) * (∫ ω, |V ω| ^ k ∂P) ^ ((m : ℝ) / (k : ℝ)) := by
      refine abs_integral_le_integral_abs.trans ?_
      have heq : (fun ω => |Q ω * V ω ^ m|) = fun ω => ‖Q ω‖ * ‖|V ω| ^ m‖ :=
        funext fun ω => by
          rw [abs_mul, abs_pow, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      rw [heq]
      refine hhold.trans_eq ?_
      have heqQ : (fun ω => ‖Q ω‖ ^ p) = fun ω => |Q ω| ^ p :=
        funext fun _ => by rw [Real.norm_eq_abs]
      have heqV : (fun ω => ‖|V ω| ^ m‖ ^ q_exp) = fun ω => |V ω| ^ k :=
        funext fun ω => by
          rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast (|V ω|) m,
            ← Real.rpow_mul (abs_nonneg _)]
          have hmq : (m : ℝ) * q_exp = (k : ℝ) := by dsimp only [q_exp]; field_simp
          rw [hmq, Real.rpow_natCast]
      have h1q : 1 / q_exp = (m : ℝ) / (k : ℝ) := by dsimp only [q_exp]; field_simp
      simp_rw [heqQ, heqV, h1q]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _))
    have hQp_int : Integrable (fun ω => |Q ω| ^ p) P := by
      have h := hLQ.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hpq.pos.le] at h
      simpa only [Real.norm_eq_abs] using h
    have hpr_eq (ω : Ω) : (|Q ω| ^ p) ^ r = |Q ω| ^ k := by
      rw [← Real.rpow_natCast (|Q ω| ^ p) r, ← Real.rpow_mul (abs_nonneg _)]
      have hpr : p * (r : ℝ) = (k : ℝ) := by dsimp only [p]; field_simp
      rw [hpr, Real.rpow_natCast]
    have hjen : (∫ ω, |Q ω| ^ p ∂P) ^ r ≤ ∫ ω, |Q ω| ^ k ∂P := by
      have hmap := (convexOn_pow r).map_integral_le (continuous_pow r).continuousOn isClosed_Ici
        (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _) hQp_int
        (hQk.congr (ae_of_all _ fun ω => by
          dsimp only [Function.comp_apply]; exact (hpr_eq ω).symm))
      exact hmap.trans_eq (integral_congr_ae (ae_of_all _ fun ω => hpr_eq ω))
    have hIQp0 : 0 ≤ ∫ ω, |Q ω| ^ p ∂P :=
      integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    calc (∫ ω, |Q ω| ^ p ∂P) ^ (1 / p)
        = ((∫ ω, |Q ω| ^ p ∂P) ^ r) ^ (1 / (k : ℝ)) := by
          rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hIQp0]
          congr 1; dsimp only [p]; field_simp
      _ ≤ (∫ ω, |Q ω| ^ k ∂P) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg hIQp0 r) hjen (by positivity)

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
  have h2k : ((2 * k : ℕ) : ℝ≥0∞) = 2 * (k : ℝ≥0∞) := by push_cast; ring
  -- `|f|^k ∈ L²` for `f ∈ L^{2k}`
  have hLp {ω : Ω} {f : Z → ℝ} (hf : MemLp f (2 * k : ℕ) (ν ω)) :
      MemLp (fun z => |f z| ^ k) (ENNReal.ofReal 2) (ν ω) := by
    have hf' : MemLp f (2 * (k : ℝ≥0∞)) (ν ω) := h2k ▸ hf
    have hpow := hf'.norm_rpow_div (q := (k : ℕ)) (Or.inr (by simp; omega)) (by simp)
    rw [ENNReal.mul_div_cancel_right (by simp; omega) (by simp)] at hpow
    simpa only [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast,
      ENNReal.ofReal_ofNat] using hpow
  have hpt_ω (ω : Ω) :
      |∫ z, A ω z * B ω z ∂ν ω| ^ k ≤
        (∫ z, A ω z ^ (2 * k) ∂ν ω) ^ (1 / (2 : ℝ)) *
          (∫ z, B ω z ^ (2 * k) ∂ν ω) ^ (1 / (2 : ℝ)) := by
    have hAB : MemLp (fun z => A ω z * B ω z) (k : ℕ) (ν ω) := by
      have := ENNReal.holderTriple_two_mul (k : ℝ≥0∞)
      exact (h2k ▸ hA ω).fun_mul (h2k ▸ hB ω)
    have hJ : |∫ z, A ω z * B ω z ∂ν ω| ^ k ≤ ∫ z, |A ω z| ^ k * |B ω z| ^ k ∂ν ω := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast, abs_mul, mul_pow]
        using norm_integral_rpow_le_integral_norm_rpow (p := (k : ℕ))
          (by exact_mod_cast hk) (by simp) hAB
    have hCS := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (hLp (hA ω))
      (hLp (hB ω))
    have habs (x : ℝ) : ‖|x| ^ k‖ = |x| ^ k := Real.norm_of_nonneg (by positivity)
    have hpow (x : ℝ) : (|x| ^ k) ^ (2 : ℝ) = x ^ (2 * k) := by
      rw [Real.rpow_two, ← pow_mul, Nat.mul_comm k 2, pow_mul, sq_abs, ← pow_mul]
    simp_rw [habs, hpow] at hCS
    exact hJ.trans hCS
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

end MeasureTheory
