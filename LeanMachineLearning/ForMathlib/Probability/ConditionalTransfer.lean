/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ConditionalProbability
public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ExpMoment
public import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment

/-!
# Transfer of averages from a conditioned measure

Talagrand, *Spin Glasses*, Section 4.5, the argument before (4.146). For a probability measure `ν`
and a measurable set `B`, `⟨1_B f⟩ = ν(B) ⟨f⟩_{ν[|B]}`, so for `f ≥ 0` the Cauchy–Schwarz inequality
on `Bᶜ` gives `∫ f dν ≤ ∫ f dν[|B] + √(ν Bᶜ) √(∫ f² dν)`.

* `MeasureTheory.Measure.cond_tilted`: `(μ.tilted f)[|B] = (μ.restrict B).tilted f`.
* `MeasureTheory.integral_le_integral_cond_add_sqrt_mul_sqrt`: the pointwise transfer.
* `MeasureTheory.integral_integral_le_integral_integral_cond_add_sqrt_mul_sqrt`: the transfer for
  random measures, averaged with the Cauchy–Schwarz inequality in `ω`.
* `MeasureTheory.integral_integral_sub_pow_le_of_transfer`: the scheme of Talagrand's proof of
  Proposition 4.5.10. Moments `√(K j / N)^j` under `ν' = ν[|B]`, the transfer with an exponentially
  small `E ν(Bᶜ)`, and a crude bound on the higher moments under `ν` give moments `√(K' k / N)^k`
  under `ν`, recentered at the mean under `ν`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Conditioning a tilted measure on a set** tilts the restricted measure: for `exp f`
integrable and `B` measurable, `(μ.tilted f)[|B] = (μ.restrict B).tilted f`. -/
theorem Measure.cond_tilted {f : α → ℝ} (hf : Integrable (fun x => Real.exp (f x)) μ)
    {B : Set α} (hB : MeasurableSet B) : (μ.tilted f)[|B] = (μ.restrict B).tilted f := by
  ext s hs
  rw [cond_apply hB, tilted_apply_eq_ofReal_integral' _ hB,
    tilted_apply_eq_ofReal_integral' _ (hB.inter hs),
    tilted_apply_eq_ofReal_integral' _ hs, Measure.restrict_restrict hs, inter_comm s B]
  simp only [integral_div]
  have hpos0 : ∀ t, 0 ≤ ∫ x in t, Real.exp (f x) ∂μ := fun t =>
    integral_nonneg fun _ => (Real.exp_pos _).le
  have hIB : ∫ x in B ∩ s, Real.exp (f x) ∂μ ≤ ∫ x in B, Real.exp (f x) ∂μ :=
    setIntegral_mono_set hf.integrableOn (ae_of_all _ fun _ => (Real.exp_pos _).le)
      inter_subset_left.eventuallyLE
  have hBZ : ∫ x in B, Real.exp (f x) ∂μ ≤ ∫ x, Real.exp (f x) ∂μ :=
    setIntegral_le_integral hf (ae_of_all _ fun _ => (Real.exp_pos _).le)
  rcases (hpos0 B).eq_or_lt with h0 | hpos
  · have hI : ∫ x in B ∩ s, Real.exp (f x) ∂μ = 0 :=
      le_antisymm (hIB.trans h0.ge) (hpos0 _)
    rw [hI, ← h0]
    simp
  · have hZ : 0 < ∫ x, Real.exp (f x) ∂μ := hpos.trans_le hBZ
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp

/-- **Transfer from a conditioned measure** (Talagrand, before (4.146)). For a probability
measure `ν`, a measurable set `B` and `f ≥ 0` in `L²(ν)`,
`∫ f dν ≤ ∫ f dν[|B] + √(ν Bᶜ) √(∫ f² dν)`. -/
theorem integral_le_integral_cond_add_sqrt_mul_sqrt {ν : Measure α} [IsProbabilityMeasure ν]
    {B : Set α} (hB : MeasurableSet B) {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : MemLp f 2 ν) :
    ∫ x, f x ∂ν ≤ ∫ x, f x ∂ν[|B] + √(ν.real Bᶜ) * √(∫ x, f x ^ 2 ∂ν) := by
  have hfi : Integrable f ν := hf.integrable one_le_two
  rw [← integral_add_compl hB hfi]
  refine add_le_add ?_ ?_
  · -- `∫_B f dν = ν(B) ∫ f dν[|B] ≤ ∫ f dν[|B]`
    have hcond : ∫ x, f x ∂ν[|B] = (ν.real B)⁻¹ * ∫ x in B, f x ∂ν := by
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
        measureReal_def]
    rw [hcond]
    rcases (measureReal_nonneg : 0 ≤ ν.real B).eq_or_lt with h0 | hpos
    · rw [Measure.restrict_eq_zero.2 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0.symm),
        integral_zero_measure]
      simp
    · have hle : ν.real B ≤ 1 := measureReal_le_one
      have hI : 0 ≤ ∫ x in B, f x ∂ν := setIntegral_nonneg hB fun x _ => hf0 x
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

/-- **Talagrand (4.146), averaged form.** Let `ν ω` be random probability measures, `B` a
measurable set and `f ≥ 0` with `f ∈ L²(ν ω)` for every `ω`. Then
`E ∫ f dν ≤ E ∫ f dν[|B] + √(E ν(Bᶜ)) √(E ∫ f² dν)`, by the pointwise bound and the
Cauchy–Schwarz inequality in `ω`. -/
theorem integral_integral_le_integral_integral_cond_add_sqrt_mul_sqrt {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (ν : Ω → Measure α)
    [∀ ω, IsProbabilityMeasure (ν ω)] {B : Set α} (hB : MeasurableSet B) {f : α → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ ω, MemLp f 2 (ν ω))
    (hc : Integrable (fun ω => ∫ x, f x ∂(ν ω)[|B]) P)
    (hp : Integrable (fun ω => (ν ω).real Bᶜ) P)
    (hq : Integrable (fun ω => ∫ x, f x ^ 2 ∂ν ω) P) :
    ∫ ω, ∫ x, f x ∂ν ω ∂P ≤ ∫ ω, ∫ x, f x ∂(ν ω)[|B] ∂P +
      √(∫ ω, (ν ω).real Bᶜ ∂P) * √(∫ ω, ∫ x, f x ^ 2 ∂ν ω ∂P) := by
  have hp0 : ∀ ω, 0 ≤ (ν ω).real Bᶜ := fun ω => measureReal_nonneg
  have hq0 : ∀ ω, 0 ≤ ∫ x, f x ^ 2 ∂ν ω := fun ω => integral_nonneg fun x => sq_nonneg _
  have hsp : MemLp (fun ω => √((ν ω).real Bᶜ)) 2 P :=
    (memLp_two_iff_integrable_sq hp.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).2
      (hp.congr (ae_of_all _ fun ω => (Real.sq_sqrt (hp0 ω)).symm))
  have hsq : MemLp (fun ω => √(∫ x, f x ^ 2 ∂ν ω)) 2 P :=
    (memLp_two_iff_integrable_sq hq.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).2
      (hq.congr (ae_of_all _ fun ω => (Real.sq_sqrt (hq0 ω)).symm))
  have hpq := hsp.integrable_mul hsq
  calc ∫ ω, ∫ x, f x ∂ν ω ∂P
      ≤ ∫ ω, (∫ x, f x ∂(ν ω)[|B] + √((ν ω).real Bᶜ) * √(∫ x, f x ^ 2 ∂ν ω)) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun x => hf0 x)
          (hc.add hpq) (ae_of_all _ fun ω =>
            integral_le_integral_cond_add_sqrt_mul_sqrt hB hf0 (hf ω))
    _ = ∫ ω, ∫ x, f x ∂(ν ω)[|B] ∂P +
          ∫ ω, √((ν ω).real Bᶜ) * √(∫ x, f x ^ 2 ∂ν ω) ∂P := integral_add hc hpq
    _ ≤ _ := by
        gcongr
        refine (le_abs_self _).trans (ProbabilityTheory.abs_integral_mul_le_of_integral_sq_le
          hsp hsq (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_ ?_)
        · simp only [Real.sq_sqrt (hp0 _), Real.sq_sqrt (integral_nonneg hp0)]; rfl
        · simp only [Real.sq_sqrt (hq0 _), Real.sq_sqrt (integral_nonneg hq0)]; rfl

/-- **Moments of a random measure from a transfer inequality.** Let `ν ω` be random probability
measures and `ν' ω` random measures, `g` a function and `a` a number, and suppose that for
`1 ≤ j ≤ k`
* `E ∫ (g - a)^(2j) dν' ≤ √(K j / N)^j` (moments under `ν'`, centered at `a`),
* `E ∫ f dν ≤ E ∫ f dν' + D e^{-N/D} √(E ∫ f² dν)` for `f = (g - a)^(2j)` (a transfer from `ν'`
  to `ν`, as for a conditioned measure `ν' = ν[|B]` with `E ν(Bᶜ)` exponentially small), and
* `E ∫ (g - a)^(4j) dν ≤ ((b²)^j)²` (a crude higher moment under `ν`).
Then, recentered at the mean `E ∫ g dν`,
`E ∫ (g - E ∫ g dν)^(2k) dν ≤ √(64 (K + b⁴ D³) k / N)^k`. -/
theorem integral_integral_sub_pow_le_of_transfer {Ω E : Type*} {_ : MeasurableSpace Ω}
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
      rw [hs, hK₁, show 4 * (K + b ^ 4 * D ^ 3) * j / N = 2 ^ 2 * ((K + b ^ 4 * D ^ 3) * j / N)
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
  -- step 2: the displacement of the center
  set δ : ℝ := (∫ ω', ∫ y, g y ∂ν ω' ∂P) - a with hδ
  have hgi1 : ∀ ω, Integrable (fun z => g z - a) (ν ω) := fun ω =>
    ((memLp_two_iff_integrable_sq ((hgm ω).sub aestronglyMeasurable_const)).2
      (by simpa using hgi ω 1 hk)).integrable one_le_two
  have hφ : ∀ ω, ∫ z, (g z - a) ∂ν ω = ∫ z, g z ∂ν ω - a := fun ω => by
    rw [integral_sub ((hgi1 ω).add (integrable_const a) |>.congr (ae_of_all _ fun z => by simp))
      (integrable_const a), integral_const, probReal_univ, one_smul]
  have hin : ∀ ω, (∫ z, (g z - a) ∂ν ω) ^ 2 ≤ ∫ z, (g z - a) ^ 2 ∂ν ω := fun ω => by
    simpa only [Real.norm_eq_abs, sq_abs, Pi.sub_apply] using sq_norm_integral_le_integral_sq_norm
      ((memLp_two_iff_integrable_sq ((hgm ω).sub aestronglyMeasurable_const)).2
        (by simpa using hgi ω 1 hk))
  have hP2 : Integrable (fun ω => ∫ z, (g z - a) ^ 2 ∂ν ω) P := by simpa using hPi 1 hk
  have hφm : AEStronglyMeasurable (fun ω => ∫ z, (g z - a) ∂ν ω) P := by
    simp_rw [hφ]; exact (hPg.sub (integrable_const a)).aestronglyMeasurable
  have hφ2 : Integrable (fun ω => (∫ z, (g z - a) ∂ν ω) ^ 2) P :=
    hP2.mono' (hφm.pow 2) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hin ω)
  have hδsq : δ ^ 2 ≤ √(K₁ / N) := by
    have e : δ = ∫ ω, ∫ z, (g z - a) ∂ν ω ∂P := by
      simp_rw [hφ]
      rw [integral_sub hPg (integrable_const a), integral_const, probReal_univ, one_smul]
    have h1 := hX 1 le_rfl hk
    simp only [mul_one, Nat.cast_one, pow_one] at h1
    rw [e]
    calc (∫ ω, ∫ z, (g z - a) ∂ν ω ∂P) ^ 2 ≤ ∫ ω, (∫ z, (g z - a) ∂ν ω) ^ 2 ∂P := by
          simpa only [Real.norm_eq_abs, sq_abs] using sq_norm_integral_le_integral_sq_norm
            ((memLp_two_iff_integrable_sq hφm).2 hφ2)
      _ ≤ ∫ ω, ∫ z, (g z - a) ^ 2 ∂ν ω ∂P := integral_mono hφ2 hP2 hin
      _ ≤ √(K₁ / N) := h1
  have hδk : δ ^ (2 * k) ≤ √(K₁ * k / N) ^ k := by
    rw [pow_mul]
    calc (δ ^ 2) ^ k ≤ √(K₁ / N) ^ k := pow_le_pow_left₀ (sq_nonneg _) hδsq k
      _ ≤ √(K₁ * k / N) ^ k := by
          gcongr
          exact le_mul_of_one_le_right hK₁0 (by exact_mod_cast hk)
  -- step 3: recenter
  have hpt : ∀ ω, ∫ z, (g z - ∫ ω', ∫ y, g y ∂ν ω' ∂P) ^ (2 * k) ∂ν ω ≤
      2 ^ (2 * k - 1) * (∫ z, (g z - a) ^ (2 * k) ∂ν ω + δ ^ (2 * k)) := fun ω => by
    have hmaj : Integrable (fun z => 2 ^ (2 * k - 1) * ((g z - a) ^ (2 * k) + (-δ) ^ (2 * k)))
        (ν ω) := ((hgi ω k le_rfl).add (integrable_const _)).const_mul _
    calc ∫ z, (g z - ∫ ω', ∫ y, g y ∂ν ω' ∂P) ^ (2 * k) ∂ν ω
        ≤ ∫ z, 2 ^ (2 * k - 1) * ((g z - a) ^ (2 * k) + (-δ) ^ (2 * k)) ∂ν ω := by
          refine integral_mono_of_nonneg
            (ae_of_all _ fun z => (even_two_mul k).pow_nonneg _) hmaj (ae_of_all _ fun z => ?_)
          have e : g z - ∫ ω', ∫ y, g y ∂ν ω' ∂P = g z - a + -δ := by rw [hδ]; ring
          simp only [e]
          exact add_pow_two_mul_le hk _ _
      _ = _ := by
          rw [integral_const_mul, integral_add (hgi ω k le_rfl) (integrable_const _),
            integral_const, probReal_univ, one_smul, Even.neg_pow (even_two_mul k)]
  have hmajP : Integrable (fun ω => 2 ^ (2 * k - 1) * (∫ z, (g z - a) ^ (2 * k) ∂ν ω +
      δ ^ (2 * k))) P := ((hPi k le_rfl).add (integrable_const _)).const_mul _
  calc ∫ ω, ∫ z, (g z - ∫ ω', ∫ y, g y ∂ν ω' ∂P) ^ (2 * k) ∂ν ω ∂P
      ≤ ∫ ω, 2 ^ (2 * k - 1) * (∫ z, (g z - a) ^ (2 * k) ∂ν ω + δ ^ (2 * k)) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω =>
          integral_nonneg fun z => (even_two_mul k).pow_nonneg _) hmajP (ae_of_all _ hpt)
    _ = 2 ^ (2 * k - 1) * (∫ ω, ∫ z, (g z - a) ^ (2 * k) ∂ν ω ∂P + δ ^ (2 * k)) := by
        rw [integral_const_mul, integral_add (hPi k le_rfl) (integrable_const _),
          integral_const, probReal_univ, one_smul]
    _ ≤ 2 ^ (2 * k - 1) * (√(K₁ * k / N) ^ k + √(K₁ * k / N) ^ k) := by
        gcongr; exact hX k hk le_rfl
    _ = 4 ^ k * √(K₁ * k / N) ^ k := by
        rw [← two_mul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega), pow_mul]
        norm_num
    _ = √(64 * (K + b ^ 4 * D ^ 3) * k / N) ^ k := by
        rw [← mul_pow, show 64 * (K + b ^ 4 * D ^ 3) * k / N = 4 ^ 2 * (K₁ * k / N) by
          rw [hK₁]; ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

end MeasureTheory
