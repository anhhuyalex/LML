/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedCond
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.PowSum
import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Transfer of averages from a conditioned measure

Talagrand, *Spin Glasses*, Section 4.5, the argument before (4.146). For a probability measure `ν`
and a measurable set `B`, `⟨1_B f⟩ = ν(B) ⟨f⟩_{ν[|B]}`, so for `f ≥ 0` the Cauchy–Schwarz inequality
on `Bᶜ` gives `∫ f dν ≤ ∫ f dν[|B] + √(ν Bᶜ) √(∫ f² dν)`.

* `MeasureTheory.integral_le_integral_cond_add_sqrt_mul_sqrt`: the pointwise transfer.
* `MeasureTheory.integral_integral_le_integral_integral_cond_add_sqrt_mul_sqrt`: the transfer for
  random measures, averaged with the Cauchy–Schwarz inequality in `ω`.
* `MeasureTheory.integral_integral_le_integral_integral_cond_add_exp_mul_sqrt`: the same transfer
  when `E ν(Bᶜ) ≤ C e^{-N/C}`; the error is then `D e^{-N/D} √(E ∫ f² dν)` with `D = 2 C + 1`.
* `MeasureTheory.integral_integral_sub_mean_pow_le_four_pow_mul`: the centre of an even moment can
  be moved to the mean at the price of a factor `4^k`.
* `MeasureTheory.integral_integral_sub_const_sq_le_two_mul`: the centre of a second moment can be
  moved from `c` to `a` at the price of a factor `2` and of the term `2 (c - a)²`.
* `MeasureTheory.sub_sq_le_two_mul_integral_integral_add`: the distance of two centres is bounded by
  the second moments around them.
* `MeasureTheory.integral_integral_sub_pow_le_of_transfer`: the scheme of Talagrand's proof of
  Proposition 4.5.10. Moments `√(K j / N)^j` under `ν' = ν[|B]`, the transfer with an exponentially
  small `E ν(Bᶜ)`, and a crude bound on the higher moments under `ν` give moments `√(K' k / N)^k`
  under `ν`, recentered at the mean under `ν`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Transfer from a conditioned measure** (Talagrand, before (4.146)). For a probability
measure `ν`, a measurable set `B` and `f ≥ 0` (`ν`-a.e.) in `L²(ν)`,
`∫ f dν ≤ ∫ f dν[|B] + √(ν Bᶜ) √(∫ f² dν)`. -/
theorem integral_le_integral_cond_add_sqrt_mul_sqrt {ν : Measure α} [IsProbabilityMeasure ν]
    {B : Set α} (hB : MeasurableSet B) {f : α → ℝ} (hf0 : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hf : MemLp f 2 ν) :
    ∫ x, f x ∂ν ≤ ∫ x, f x ∂ν[|B] + √(ν.real Bᶜ) * √(∫ x, f x ^ 2 ∂ν) := by
  have hfi : Integrable f ν := hf.integrable one_le_two
  rw [← integral_add_compl hB hfi]
  refine add_le_add ?_ ?_
  · -- `∫_B f dν = ν(B) ∫ f dν[|B] ≤ ∫ f dν[|B]`
    have hcond : ∫ x, f x ∂ν[|B] = (ν.real B)⁻¹ * ∫ x in B, f x ∂ν := by
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv]
      rw [smul_eq_mul, measureReal_def]
    rw [hcond]
    rcases (measureReal_nonneg : 0 ≤ ν.real B).eq_or_lt with h0 | hpos
    · rw [Measure.restrict_eq_zero.2 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0.symm),
        integral_zero_measure]
      simp
    · have hle : ν.real B ≤ 1 := measureReal_le_one
      have hI : 0 ≤ ∫ x in B, f x ∂ν := setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae hf0)
      calc ∫ x in B, f x ∂ν = ν.real B * ((ν.real B)⁻¹ * ∫ x in B, f x ∂ν) := by
            field_simp
        _ ≤ 1 * ((ν.real B)⁻¹ * ∫ x in B, f x ∂ν) := by gcongr
        _ = _ := one_mul _
  · have h := ProbabilityTheory.norm_setIntegral_le_mul_of_integral_sq_le hB.compl
      (measure_ne_top _ _) hf (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sq_sqrt measureReal_nonneg).ge
      (by simp only [Real.norm_eq_abs, sq_abs]; exact (Real.sq_sqrt (integral_nonneg fun x =>
        sq_nonneg _)).ge)
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h)

/-- **Moving the centre of a second moment.** For random probability measures `G ω`, the mean square
distance of `F` to `a` is at most twice the one to `c`, plus `2 (c - a)²`. -/
theorem integral_integral_sub_const_sq_le_two_mul {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Measure S}
    [∀ ω, IsProbabilityMeasure (G ω)] {F : Ω → S → ℝ} (hF : ∀ ω, MemLp (F ω) 2 (G ω))
    (hG : ∀ c : ℝ, Integrable (fun ω => ∫ s, (F ω s - c) ^ 2 ∂G ω) P) (c a : ℝ) :
    ∫ ω, ∫ s, (F ω s - a) ^ 2 ∂G ω ∂P ≤
      2 * ∫ ω, ∫ s, (F ω s - c) ^ 2 ∂G ω ∂P + 2 * (c - a) ^ 2 := by
  have h1 (ω : Ω) : ∫ s, (F ω s - a) ^ 2 ∂G ω ≤
      2 * ∫ s, (F ω s - c) ^ 2 ∂G ω + 2 * (c - a) ^ 2 := by
    have i1 : Integrable (fun s => (F ω s - a) ^ 2) (G ω) :=
      ((hF ω).sub (memLp_const a)).integrable_sq
    have i2 : Integrable (fun s => (F ω s - c) ^ 2) (G ω) :=
      ((hF ω).sub (memLp_const c)).integrable_sq
    have h2 := integral_mono i1 ((i2.const_mul 2).add (integrable_const (2 * (c - a) ^ 2)))
      fun s => by
        simp only [Pi.add_apply]
        linarith [sq_nonneg (F ω s - c - (c - a))]
    rw [integral_add' (i2.const_mul 2) (integrable_const _), integral_const_mul] at h2
    simpa using h2
  refine (integral_mono (hG a) (((hG c).const_mul 2).add (integrable_const _)) h1).trans_eq ?_
  rw [integral_add' ((hG c).const_mul 2) (integrable_const _), integral_const_mul]
  simp

/-- **Two centres of a second moment.** For random probability measures `G ω`, the square of the
distance of two centres `a` and `c` is at most twice the sum of the mean square distances of `F` to
`a` and to `c`. -/
theorem sub_sq_le_two_mul_integral_integral_add {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Measure S}
    [∀ ω, IsProbabilityMeasure (G ω)] {F : Ω → S → ℝ} (hF : ∀ ω, MemLp (F ω) 2 (G ω))
    (hG : ∀ c : ℝ, Integrable (fun ω => ∫ s, (F ω s - c) ^ 2 ∂G ω) P) (a c : ℝ) :
    (a - c) ^ 2 ≤ 2 * ∫ ω, ∫ s, (F ω s - a) ^ 2 ∂G ω ∂P +
      2 * ∫ ω, ∫ s, (F ω s - c) ^ 2 ∂G ω ∂P := by
  have hi (ω : Ω) (b : ℝ) : Integrable (fun s => (F ω s - b) ^ 2) (G ω) :=
    ((hF ω).sub (memLp_const b)).integrable_sq
  have h (ω : Ω) : (a - c) ^ 2 ≤ 2 * ∫ s, (F ω s - a) ^ 2 ∂G ω + 2 * ∫ s, (F ω s - c) ^ 2 ∂G ω := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi ω a).const_mul 2) ((hi ω c).const_mul 2)]
    simpa using integral_mono (integrable_const ((a - c) ^ 2))
      (((hi ω a).const_mul 2).add ((hi ω c).const_mul 2)) fun s => by
        simp only [Pi.add_apply]
        linarith [sq_nonneg (F ω s - a + (F ω s - c))]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hG a).const_mul 2) ((hG c).const_mul 2)]
  simpa using integral_mono (integrable_const ((a - c) ^ 2))
    (((hG a).const_mul 2).add ((hG c).const_mul 2)) h

/-- **Talagrand (4.146), averaged form.** Let `ν ω` be random probability measures, `B` a
measurable set and `f ω ≥ 0` random functions with `f ω ∈ L²(ν ω)` for every `ω`. Then
`E ∫ f dν ≤ E ∫ f dν[|B] + √(E ν(Bᶜ)) √(E ∫ f² dν)`, by the pointwise bound and the
Cauchy–Schwarz inequality in `ω`. -/
theorem integral_integral_le_integral_integral_cond_add_sqrt_mul_sqrt {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (ν : Ω → Measure α)
    [∀ ω, IsProbabilityMeasure (ν ω)] {B : Set α} (hB : MeasurableSet B) {f : Ω → α → ℝ}
    (hf0 : ∀ ω x, 0 ≤ f ω x) (hf : ∀ ω, MemLp (f ω) 2 (ν ω))
    (hc : Integrable (fun ω => ∫ x, f ω x ∂(ν ω)[|B]) P)
    (hp : Integrable (fun ω => (ν ω).real Bᶜ) P)
    (hq : Integrable (fun ω => ∫ x, f ω x ^ 2 ∂ν ω) P) :
    ∫ ω, ∫ x, f ω x ∂ν ω ∂P ≤ ∫ ω, ∫ x, f ω x ∂(ν ω)[|B] ∂P +
      √(∫ ω, (ν ω).real Bᶜ ∂P) * √(∫ ω, ∫ x, f ω x ^ 2 ∂ν ω ∂P) := by
  have hp0 : ∀ ω, 0 ≤ (ν ω).real Bᶜ := fun ω => measureReal_nonneg
  have hq0 : ∀ ω, 0 ≤ ∫ x, f ω x ^ 2 ∂ν ω := fun ω => integral_nonneg fun x => sq_nonneg _
  have hsp : MemLp (fun ω => √((ν ω).real Bᶜ)) 2 P :=
    (memLp_two_iff_integrable_sq hp.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).2
      (hp.congr (ae_of_all _ fun ω => (Real.sq_sqrt (hp0 ω)).symm))
  have hsq : MemLp (fun ω => √(∫ x, f ω x ^ 2 ∂ν ω)) 2 P :=
    (memLp_two_iff_integrable_sq hq.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).2
      (hq.congr (ae_of_all _ fun ω => (Real.sq_sqrt (hq0 ω)).symm))
  have hpq := hsp.integrable_mul hsq
  calc ∫ ω, ∫ x, f ω x ∂ν ω ∂P
      ≤ ∫ ω, (∫ x, f ω x ∂(ν ω)[|B] + √((ν ω).real Bᶜ) * √(∫ x, f ω x ^ 2 ∂ν ω)) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun x => hf0 ω x)
          (hc.add hpq) (ae_of_all _ fun ω =>
            integral_le_integral_cond_add_sqrt_mul_sqrt hB (ae_of_all _ (hf0 ω)) (hf ω))
    _ = ∫ ω, ∫ x, f ω x ∂(ν ω)[|B] ∂P +
          ∫ ω, √((ν ω).real Bᶜ) * √(∫ x, f ω x ^ 2 ∂ν ω) ∂P := integral_add hc hpq
    _ ≤ _ := by
        gcongr
        refine (le_abs_self _).trans (ProbabilityTheory.abs_integral_mul_le_of_integral_sq_le
          hsp hsq (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_ ?_)
        · simp only [Real.sq_sqrt (hp0 _), Real.sq_sqrt (integral_nonneg hp0)]; rfl
        · simp only [Real.sq_sqrt (hq0 _), Real.sq_sqrt (integral_nonneg hq0)]; rfl

/-- **Transfer from a conditioned measure with an exponentially small error.** In the setting of
`integral_integral_le_integral_integral_cond_add_sqrt_mul_sqrt`, let `E ν(Bᶜ) ≤ C e^{-N/C}` with
`C > 0` and `N ≥ 0`. Then, with `D = 2 C + 1`,
`E ∫ f dν ≤ E ∫ f dν[|B] + D e^{-N/D} √(E ∫ f² dν)`. -/
theorem integral_integral_le_integral_integral_cond_add_exp_mul_sqrt {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (ν : Ω → Measure α)
    [∀ ω, IsProbabilityMeasure (ν ω)] {B : Set α} (hB : MeasurableSet B) {f : Ω → α → ℝ}
    (hf0 : ∀ ω x, 0 ≤ f ω x) (hf : ∀ ω, MemLp (f ω) 2 (ν ω))
    (hc : Integrable (fun ω => ∫ x, f ω x ∂(ν ω)[|B]) P)
    (hp : Integrable (fun ω => (ν ω).real Bᶜ) P)
    (hq : Integrable (fun ω => ∫ x, f ω x ^ 2 ∂ν ω) P) {C N : ℝ} (hC : 0 < C) (hN : 0 ≤ N)
    (hout : ∫ ω, (ν ω).real Bᶜ ∂P ≤ C * Real.exp (-(N / C))) :
    ∫ ω, ∫ x, f ω x ∂ν ω ∂P ≤ ∫ ω, ∫ x, f ω x ∂(ν ω)[|B] ∂P +
      (2 * C + 1) * Real.exp (-(N / (2 * C + 1))) * √(∫ ω, ∫ x, f ω x ^ 2 ∂ν ω ∂P) := by
  refine (integral_integral_le_integral_integral_cond_add_sqrt_mul_sqrt ν hB hf0 hf hc hp hq).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) _)
  calc √(∫ ω, (ν ω).real Bᶜ ∂P) ≤ √(C * Real.exp (-(N / C))) := Real.sqrt_le_sqrt hout
    _ = √C * Real.exp (-(N / (2 * C))) := by
        rw [Real.sqrt_mul hC.le, ← Real.exp_half]
        congr 2
        ring
    _ ≤ (2 * C + 1) * Real.exp (-(N / (2 * C + 1))) := by
        gcongr
        · nlinarith [Real.sq_sqrt hC.le, Real.sqrt_nonneg C]
        · linarith

/-- **Recentering an even moment of a two-level law.** For random probability measures `ν ω` and
`k ≥ 1`, the moment of order `2 k` around the overall mean `E ∫ g dν` is at most `4^k` times the
moment around any constant `a`. -/
theorem integral_integral_sub_mean_pow_le_four_pow_mul {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Ω → Measure E}
    [∀ ω, IsProbabilityMeasure (ν ω)] {g : Ω → E → ℝ} (a : ℝ) {k : ℕ} (hk : k ≠ 0)
    (hgm : ∀ ω, AEStronglyMeasurable (g ω) (ν ω))
    (hgi : ∀ ω, Integrable (fun z => (g ω z - a) ^ (2 * k)) (ν ω))
    (hPi : Integrable (fun ω => ∫ z, (g ω z - a) ^ (2 * k) ∂ν ω) P)
    (hPg : Integrable (fun ω => ∫ z, g ω z ∂ν ω) P) :
    ∫ ω, ∫ z, (g ω z - ∫ ω', ∫ y, g ω' y ∂ν ω' ∂P) ^ (2 * k) ∂ν ω ∂P ≤
      4 ^ k * ∫ ω, ∫ z, (g ω z - a) ^ (2 * k) ∂ν ω ∂P := by
  have heven := even_two_mul k
  have hgma := fun ω => (hgm ω).sub (aestronglyMeasurable_const (b := a))
  have hga : ∀ ω, Integrable (fun z => g ω z - a) (ν ω) := fun ω =>
    ((integrable_const 1).add (hgi ω)).mono' (hgma ω) (ae_of_all _ fun z => by
      rw [Pi.add_apply, ← heven.pow_abs (g ω z - a), Real.norm_eq_abs]
      rcases le_total |g ω z - a| 1 with h1 | h1
      · exact h1.trans (le_add_of_nonneg_right (by positivity))
      · exact (le_self_pow₀ h1 (by omega)).trans (le_add_of_nonneg_left zero_le_one))
  have hφ : ∀ ω, ∫ z, (g ω z - a) ∂ν ω = ∫ z, g ω z ∂ν ω - a := fun ω => by
    rw [integral_sub (((hga ω).add (integrable_const a)).congr (ae_of_all _ fun z => by simp))
      (integrable_const a), integral_const, probReal_univ, one_smul]
  set δ : ℝ := ∫ ω, ∫ z, g ω z ∂ν ω ∂P with hδ
  -- the displacement of the center
  have hin : ∀ ω, (∫ z, g ω z ∂ν ω - a) ^ (2 * k) ≤ ∫ z, (g ω z - a) ^ (2 * k) ∂ν ω := fun ω =>
    hφ ω ▸ pow_integral_le_integral_pow_of_even heven (hgi ω)
  have hφi : Integrable (fun ω => (∫ z, g ω z ∂ν ω - a) ^ (2 * k)) P :=
    hPi.mono' ((hPg.aestronglyMeasurable.sub aestronglyMeasurable_const).pow _)
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (heven.pow_nonneg _)]; exact hin ω)
  have hshift : (a - δ) ^ (2 * k) ≤ ∫ ω, ∫ z, (g ω z - a) ^ (2 * k) ∂ν ω ∂P := by
    have e : δ - a = ∫ ω, (∫ z, g ω z ∂ν ω - a) ∂P := by
      rw [integral_sub hPg (integrable_const a), integral_const, probReal_univ, one_smul]
    rw [← heven.neg_pow, neg_sub, e]
    exact (pow_integral_le_integral_pow_of_even heven hφi).trans (integral_mono hφi hPi hin)
  -- recenter
  have hpt : ∀ ω, ∫ z, (g ω z - δ) ^ (2 * k) ∂ν ω ≤
      2 ^ (2 * k - 1) * (∫ z, (g ω z - a) ^ (2 * k) ∂ν ω + (a - δ) ^ (2 * k)) := fun ω => by
    simpa using (integral_add_pow_two_mul_le (hgma ω) aestronglyMeasurable_const (hgi ω)
      (integrable_const ((a - δ) ^ (2 * k)))).2
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun z =>
    heven.pow_nonneg _) ((hPi.add (integrable_const _)).const_mul _) (ae_of_all _ hpt)).trans ?_
  rw [integral_const_mul, integral_add' hPi (integrable_const _), integral_const]
  rw [probReal_univ, one_smul]
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hshift _) (by positivity)).trans_eq ?_
  rw [← two_mul, ← mul_assoc, ← pow_succ]
  rw [show 2 * k - 1 + 1 = 2 * k by omega, pow_mul]
  norm_num

/-- **Moments of a random measure from a transfer inequality.** Let `ν ω` be random probability
measures and `ν' ω` random measures, `g` a function and `a` a number, and suppose that for
`1 ≤ j ≤ k`
* `E ∫ (g - a)^(2j) dν' ≤ √(K j / N)^j` (moments under `ν'`, centered at `a`),
* `E ∫ f dν ≤ E ∫ f dν' + D e^{-N/D} √(E ∫ f² dν)` for `f = (g - a)^(2j)` (a transfer from `ν'`
  to `ν`, as for a conditioned measure `ν' = ν[|B]` with `E ν(Bᶜ)` exponentially small), and
* `E ∫ (g - a)^(4j) dν ≤ ((b²)^j)²` (a crude higher moment under `ν`).
Then, recentered at the mean `E ∫ g dν`,
`E ∫ (g - E ∫ g dν)^(2k) dν ≤ √(64 (K + b⁴ D³) k / N)^k`. -/
theorem integral_integral_sub_pow_le_of_transfer {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] (ν ν' : Ω → Measure E)
    [∀ ω, IsProbabilityMeasure (ν ω)] {g : E → ℝ} {a K D b N : ℝ} (hK : 0 ≤ K) (hD : 1 ≤ D)
    (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k) (hgm : ∀ ω, AEStronglyMeasurable g (ν ω))
    (hgi : ∀ ω, ∀ j ≤ k, Integrable (fun z => (g z - a) ^ (2 * j)) (ν ω))
    (hPi : ∀ j ≤ k, Integrable (fun ω => ∫ z, (g z - a) ^ (2 * j) ∂ν ω) P)
    (hPg : Integrable (fun ω => ∫ z, g z ∂ν ω) P)
    (hstar : ∀ j, 1 ≤ j → j ≤ k →
      ∫ ω, ∫ z, (g z - a) ^ (2 * j) ∂ν' ω ∂P ≤ √(K * j / N) ^ j)
    (htrans : ∀ j, 1 ≤ j → j ≤ k →
      ∫ ω, ∫ z, (g z - a) ^ (2 * j) ∂ν ω ∂P ≤ ∫ ω, ∫ z, (g z - a) ^ (2 * j) ∂ν' ω ∂P +
        D * Real.exp (-(N / D)) * √(∫ ω, ∫ z, ((g z - a) ^ (2 * j)) ^ 2 ∂ν ω ∂P))
    (hmom : ∀ j, 1 ≤ j → j ≤ k →
      ∫ ω, ∫ z, ((g z - a) ^ (2 * j)) ^ 2 ∂ν ω ∂P ≤ ((b ^ 2) ^ j) ^ 2) :
    ∫ ω, ∫ z, (g z - ∫ ω', ∫ y, g y ∂ν ω' ∂P) ^ (2 * k) ∂ν ω ∂P ≤
      √(64 * (K + b ^ 4 * D ^ 3) * k / N) ^ k := by
  set K₁ : ℝ := 4 * (K + b ^ 4 * D ^ 3) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  -- step 1: the moments under `ν`, centered at `a`
  have hX : ∀ j, 1 ≤ j → j ≤ k →
      ∫ ω, ∫ z, (g z - a) ^ (2 * j) ∂ν ω ∂P ≤ √(K₁ * j / N) ^ j := fun j hj1 hjk => by
    have hsq : √(∫ ω, ∫ z, ((g z - a) ^ (2 * j)) ^ 2 ∂ν ω ∂P) ≤ (b ^ 2) ^ j :=
      Real.sqrt_le_iff.2 ⟨by positivity, hmom j hj1 hjk⟩
    have hexp := Real.sq_pow_mul_exp_neg_le_sqrt_pow b hD hN hj1
    have hb0 : 0 ≤ b ^ 4 * D ^ 3 := by have := zero_le_one.trans hD; positivity
    have h1 : √(K * j / N) ^ j ≤ √((K + b ^ 4 * D ^ 3) * j / N) ^ j := by
      gcongr; exact le_add_of_nonneg_right hb0
    have h2 : √(b ^ 4 * D ^ 3 * j / N) ^ j ≤ √((K + b ^ 4 * D ^ 3) * j / N) ^ j := by
      gcongr; exact le_add_of_nonneg_left hK
    set s : ℝ := √((K + b ^ 4 * D ^ 3) * j / N) with hs
    have h2s : √(K₁ * j / N) = 2 * s := by
      rw [hs, hK₁]
      rw [show 4 * (K + b ^ 4 * D ^ 3) * j / N = 2 ^ 2 * ((K + b ^ 4 * D ^ 3) * j / N)
        by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have h2j : (2 : ℝ) ≤ 2 ^ j := le_self_pow₀ one_le_two (by omega)
    calc ∫ ω, ∫ z, (g z - a) ^ (2 * j) ∂ν ω ∂P
        ≤ √(K * j / N) ^ j + D * Real.exp (-(N / D)) * (b ^ 2) ^ j :=
          (htrans j hj1 hjk).trans (add_le_add (hstar j hj1 hjk)
            (mul_le_mul_of_nonneg_left hsq (by positivity)))
      _ ≤ s ^ j + s ^ j := by
          refine add_le_add h1 (le_trans (le_of_eq (by ring)) (hexp.trans h2))
      _ ≤ 2 ^ j * s ^ j := by rw [← two_mul]; gcongr
      _ = √(K₁ * j / N) ^ j := by rw [h2s, mul_pow]
  -- step 2: recenter
  refine (integral_integral_sub_mean_pow_le_four_pow_mul a (by omega) hgm (fun ω => hgi ω k le_rfl)
    (hPi k le_rfl) hPg).trans ((mul_le_mul_of_nonneg_left (hX k hk le_rfl) (by positivity)).trans_eq
      ?_)
  rw [← mul_pow, show 64 * (K + b ^ 4 * D ^ 3) * k / N = 4 ^ 2 * (K₁ * k / N) by
    rw [hK₁]; ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

end MeasureTheory
