/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IteratedHolder
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Bounds for replica pair terms

A bounded multiplier of a covariance kernel contributes a mixed pair moment and a first-moment
correction. The finite-sum estimate counts the ordered pairs in a replica derivative.
`abs_integral_replicaPairAverage_tilted_mul_le` combines both with Hölder's inequality: an
environment-averaged pair average whose kernel is a distance-dominated factor times a bounded
factor is bounded by a Hölder product of moments plus a first-moment error.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MeasureTheory

/-- A bounded multiplier and a pair kernel dominated by a nonnegative distance plus a
constant give a mixed pair moment and an error times the original first moment. -/
theorem integral_pi_pair_mul_bound
    {Ω α R ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R] [Fintype ι]
    (P : Measure Ω) (ν : Ω → Measure α) [∀ ω, IsProbabilityMeasure (ν ω)]
    {e : R → ι} (he : Function.Injective e) (i j : ι)
    {f : Ω → (R → α) → ℝ}
    (hf : ∀ᵐ ω ∂P, Integrable (f ω) (Measure.pi fun _ : R => ν ω))
    (hf₁ : Integrable (fun ω => ∫ a, |f ω a| ∂(Measure.pi fun _ : R => ν ω)) P)
    {d : α → α → ℝ} (hd : Measurable fun a : α × α => d a.1 a.2)
    {L ε : ℝ} (hd0 : ∀ a b, 0 ≤ d a b) (hdL : ∀ a b, d a b ≤ L) (hε : 0 ≤ ε)
    (C : α → α → ℝ) (hC : ∀ a b, |C a b| ≤ d a b + ε)
    (H : Ω → (ι → α) → ℝ) {K : ℝ} (hH : ∀ ω σ, |H ω σ| ≤ K)
    (hM : AEStronglyMeasurable (fun ω => ∫ σ : ι → α,
      |f ω (σ ∘ e)| * d (σ i) (σ j) ∂(Measure.pi fun _ : ι => ν ω)) P) :
    let T (ω : Ω) :=
      ∫ σ : ι → α, f ω (σ ∘ e) * C (σ i) (σ j) * H ω σ ∂(Measure.pi fun _ : ι => ν ω)
    (AEStronglyMeasurable T P → Integrable T P) ∧
    |∫ ω, T ω ∂P| ≤
      K * ((∫ ω, ∫ σ : ι → α, |f ω (σ ∘ e)| * d (σ i) (σ j)
        ∂(Measure.pi fun _ : ι => ν ω) ∂P) +
      ε * ∫ ω, ∫ a, |f ω a| ∂(Measure.pi fun _ : R => ν ω) ∂P) := by
  intro T
  let A (ω : Ω) := ∫ a, |f ω a| ∂(Measure.pi fun _ : R => ν ω)
  let M (ω : Ω) := ∫ σ : ι → α, |f ω (σ ∘ e)| * d (σ i) (σ j)
    ∂(Measure.pi fun _ : ι => ν ω)
  have hd₁ : Measurable fun σ : ι → α => d (σ i) (σ j) :=
    hd.comp (show Measurable (fun σ : ι → α => (σ i, σ j)) from
      (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have h₁ (ω : Ω) (hω : Integrable (f ω) (Measure.pi fun _ : R => ν ω)) :
      Integrable (fun σ : ι → α => |f ω (σ ∘ e)|) (Measure.pi fun _ : ι => ν ω) :=
    (measurePreserving_pi_comp_injective (ν ω) he).integrable_comp_of_integrable hω.abs
  have hA (ω : Ω) (hω : Integrable (f ω) (Measure.pi fun _ : R => ν ω)) :
      (∫ σ : ι → α, |f ω (σ ∘ e)| ∂(Measure.pi fun _ : ι => ν ω)) = A ω :=
    integral_pi_comp_injective (ν ω) he (fun a => |f ω a|) hω.abs.aestronglyMeasurable
  have hMi (ω : Ω) (hω : Integrable (f ω) (Measure.pi fun _ : R => ν ω)) :
      Integrable (fun σ : ι → α => |f ω (σ ∘ e)| * d (σ i) (σ j))
        (Measure.pi fun _ : ι => ν ω) :=
    ((h₁ ω hω).bdd_mul_of_abs_le (C := L) hd₁.aestronglyMeasurable
      (ae_of_all _ fun σ => by rw [abs_of_nonneg (hd0 _ _)]; exact hdL _ _)).congr
      (ae_of_all _ fun σ => mul_comm _ _)
  have hMint : Integrable M P := by
    refine (hf₁.const_mul L).mono' hM (hf.mono fun ω hω => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun σ => mul_nonneg (abs_nonneg _) (hd0 _ _))]
    calc
      M ω ≤ ∫ σ : ι → α, L * |f ω (σ ∘ e)| ∂(Measure.pi fun _ : ι => ν ω) :=
        integral_mono (hMi ω hω) ((h₁ ω hω).const_mul L) fun σ => by
          rw [mul_comm L]
          exact mul_le_mul_of_nonneg_left (hdL _ _) (abs_nonneg _)
      _ = L * A ω := by rw [integral_const_mul, hA ω hω]
  have hBd : ∀ᵐ ω ∂P, |∫ σ : ι → α, f ω (σ ∘ e) * C (σ i) (σ j) * H ω σ
        ∂(Measure.pi fun _ : ι => ν ω)| ≤ K * (M ω + ε * A ω) := by
    filter_upwards [hf] with ω hω
    have hg := ((hMi ω hω).add ((h₁ ω hω).const_mul ε)).const_mul K
    have hp (σ : ι → α) : |f ω (σ ∘ e) * C (σ i) (σ j) * H ω σ| ≤
        K * (|f ω (σ ∘ e)| * d (σ i) (σ j) + ε * |f ω (σ ∘ e)|) := by
      rw [abs_mul, abs_mul]
      calc _ ≤ (|f ω (σ ∘ e)| * (d (σ i) (σ j) + ε)) * K :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hC _ _) (abs_nonneg _)) (hH _ _)
            (abs_nonneg _) (mul_nonneg (abs_nonneg _) (add_nonneg (hd0 _ _) hε))
        _ = _ := by ring
    have hh := norm_integral_le_of_norm_le
      (f := fun σ : ι → α => f ω (σ ∘ e) * C (σ i) (σ j) * H ω σ) hg (ae_of_all _ fun σ => by
      change ‖f ω (σ ∘ e) * C (σ i) (σ j) * H ω σ‖ ≤
        K * (|f ω (σ ∘ e)| * d (σ i) (σ j) + ε * |f ω (σ ∘ e)|)
      simpa only [Real.norm_eq_abs] using hp σ)
    change ‖∫ σ : ι → α, f ω (σ ∘ e) * C (σ i) (σ j) * H ω σ
        ∂(Measure.pi fun _ : ι => ν ω)‖ ≤
      ∫ σ : ι → α, K * (|f ω (σ ∘ e)| * d (σ i) (σ j) + ε * |f ω (σ ∘ e)|)
        ∂(Measure.pi fun _ : ι => ν ω) at hh
    rw [integral_const_mul, integral_add (hMi ω hω) ((h₁ ω hω).const_mul ε),
      integral_const_mul, hA ω hω] at hh
    simpa only [Real.norm_eq_abs] using hh
  have hI := (hMint.add (hf₁.const_mul ε)).const_mul K
  have hBn := hBd.mono fun ω hω => by
    simpa only [← Real.norm_eq_abs] using hω
  refine ⟨fun hm => hI.mono' hm hBn, ?_⟩
  have h := norm_integral_le_of_norm_le hI hBn
  change ‖∫ ω, T ω ∂P‖ ≤ ∫ ω, K * (M ω + ε * A ω) ∂P at h
  rw [Real.norm_eq_abs, integral_const_mul, integral_add hMint (hf₁.const_mul ε),
    integral_const_mul] at h
  exact h

/-- The section and disorder first moments of a replica observable follow from its power
moments when the disorder measure is finite. No normalization of the Gibbs measures is needed:
`μ.tilted (E ω)` is always zero or a probability measure. -/
theorem integrable_pi_tilted_and_integrable_integral_abs_of_rpow
    {Ω α R : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R]
    (P : Measure Ω) [IsFiniteMeasure P] {μ : Measure α} [IsFiniteMeasure μ]
    {E : Ω → α → ℝ}
    (hE : Measurable fun x : Ω × α => E x.1 x.2)
    {f : Ω → (R → α) → ℝ} (hf : Measurable fun x : Ω × (R → α) => f x.1 x.2)
    {p : ℝ} (hp : 1 ≤ p)
    (hpi : ∀ᵐ ω ∂P, Integrable (fun a => |f ω a| ^ p)
      (Measure.pi fun _ : R => μ.tilted (E ω)))
    (hpow : Integrable (fun ω => ∫ a, |f ω a| ^ p
      ∂(Measure.pi fun _ : R => μ.tilted (E ω))) P) :
    (∀ᵐ ω ∂P, Integrable (f ω) (Measure.pi fun _ : R => μ.tilted (E ω))) ∧
      Integrable (fun ω => ∫ a, |f ω a| ∂(Measure.pi fun _ : R => μ.tilted (E ω))) P := by
  have hb (x : ℝ) : |x| ≤ 1 + |x| ^ p := by
    rcases le_or_gt |x| 1 with h | h
    · linarith [Real.rpow_nonneg (abs_nonneg x) p]
    · have hpow : |x| ≤ |x| ^ p := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h.le hp
      linarith
  have hf_section (ω : Ω) : Measurable (f ω) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have habs : Measurable (fun ω => ∫ a, |f ω a| ∂(Measure.pi fun _ : R => μ.tilted (E ω))) :=
    measurable_integral_pi_tilted hE (by simpa only [Real.norm_eq_abs] using hf.norm)
  have hfi : ∀ᵐ ω ∂P, Integrable (f ω) (Measure.pi fun _ : R => μ.tilted (E ω)) :=
    hpi.mono fun ω hω =>
      ((integrable_const (1 : ℝ)).add hω).mono' (hf_section ω).aestronglyMeasurable
        (ae_of_all _ fun a => by simpa only [Real.norm_eq_abs, Pi.add_apply] using hb (f ω a))
  refine ⟨hfi, ((integrable_const (1 : ℝ)).add hpow).mono' habs.aestronglyMeasurable ?_⟩
  filter_upwards [hfi, hpi] with ω hω hωp
  rw [Real.norm_of_nonneg (integral_nonneg fun a => abs_nonneg (f ω a))]
  calc
    _ ≤ ∫ a, (1 + |f ω a| ^ p) ∂(Measure.pi fun _ : R => μ.tilted (E ω)) :=
      integral_mono hω.abs ((integrable_const _).add hωp) (fun a => hb (f ω a))
    _ ≤ _ := by
      rw [integral_add (integrable_const _) hωp, integral_const, smul_eq_mul, mul_one]
      exact add_le_add_left measureReal_le_one _

/-- **Iterated Hölder for a random replica Gibbs law on an arbitrary state space.**
For interior conjugate exponents `Real.HolderConjugate p q`, if `f ω` is in `L^p` under `pi (ν ω)`
and `d` is in `L^q` for almost every two-replica law (each `ν ω` zero or a probability measure),
with integrable conditional moments, the expected pair average of
`|f ω (σ ∘ e)| * d (σ r₁) (σ r₂)` (`r₁ ≠ r₂`) is bounded by the product of the iterated `L^p` and
`L^q` moments. -/
theorem integral_integral_pair_holder_prob
    {Ω α R ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R] [Fintype ι]
    (P : Measure Ω)
    (ν : Ω → Measure α) [∀ ω, IsZeroOrProbabilityMeasure (ν ω)]
    {e : R → ι} (he : Function.Injective e) {r₁ r₂ : ι} (hr : r₁ ≠ r₂)
    {f : Ω → (R → α) → ℝ}
    {d : α → α → ℝ} (hd0 : ∀ a b, 0 ≤ d a b)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (hfp_mem : ∀ᵐ ω ∂P, MemLp (f ω) (ENNReal.ofReal p) (Measure.pi fun _ : R => ν ω))
    (hfp_int : Integrable (fun ω => ∫ a, |f ω a| ^ p ∂(Measure.pi fun _ : R => ν ω)) P)
    (hdq_mem : ∀ᵐ ω ∂P, MemLp (fun τ : Fin 2 → α => d (τ 0) (τ 1)) (ENNReal.ofReal q)
      (Measure.pi fun _ : Fin 2 => ν ω))
    (hdq_int : Integrable
      (fun ω => ∫ τ : Fin 2 → α, d (τ 0) (τ 1) ^ q ∂(Measure.pi fun _ : Fin 2 => ν ω)) P) :
    ∫ ω, ∫ σ : ι → α, |f ω (fun r => σ (e r))| * d (σ r₁) (σ r₂)
        ∂(Measure.pi fun _ : ι => ν ω) ∂P ≤
      (∫ ω, ∫ a : R → α, |f ω a| ^ p ∂(Measure.pi fun _ : R => ν ω) ∂P) ^ (1 / p) *
      (∫ ω, ∫ τ : Fin 2 → α, d (τ 0) (τ 1) ^ q
        ∂(Measure.pi fun _ : Fin 2 => ν ω) ∂P) ^ (1 / q) := by
  have : Nonempty ι := ⟨r₁⟩
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  set A : Ω → ℝ := fun ω => ∫ a : R → α, |f ω a| ^ p ∂(Measure.pi fun _ : R => ν ω)
  set B : Ω → ℝ :=
    fun ω => ∫ τ : Fin 2 → α, d (τ 0) (τ 1) ^ q ∂(Measure.pi fun _ : Fin 2 => ν ω)
  have hA0 : ∀ ω, 0 ≤ A ω := fun ω => integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hB0 : ∀ ω, 0 ≤ B ω := fun ω => integral_nonneg fun _ => Real.rpow_nonneg (hd0 _ _) _
  have hρ : Function.Injective (![r₁, r₂] : Fin 2 → ι) := Matrix.injective_pair_iff_ne.2 hr
  have hinner : ∀ᵐ ω ∂P, ∫ σ : ι → α, |f ω (fun r => σ (e r))| * d (σ r₁) (σ r₂)
        ∂(Measure.pi fun _ : ι => ν ω) ≤ A ω ^ (1 / p) * B ω ^ (1 / q) := by
    filter_upwards [hfp_mem, hdq_mem] with ω hf hd
    rcases eq_zero_or_isProbabilityMeasure (ν ω) with h0 | _
    · simp only [h0, pi_const_zero_eq_zero, integral_zero_measure]
      exact mul_nonneg (Real.rpow_nonneg (hA0 ω) _) (Real.rpow_nonneg (hB0 ω) _)
    · have hmp_e := measurePreserving_pi_comp_injective (ν ω) he
      have hf_ι : MemLp (fun σ : ι → α => |f ω (fun r => σ (e r))|) (ENNReal.ofReal p)
          (Measure.pi fun _ : ι => ν ω) :=
        hf.abs.comp_measurePreserving hmp_e
      have hd_ι : MemLp (fun σ : ι → α => d (σ r₁) (σ r₂)) (ENNReal.ofReal q)
          (Measure.pi fun _ : ι => ν ω) :=
        hd.comp_measurePreserving (measurePreserving_pi_comp_injective (ν ω) hρ)
      have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := Measure.pi fun _ : ι => ν ω) hpq
        (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => hd0 _ _) hf_ι hd_ι
      have he1 : ∫ σ : ι → α, |f ω (fun r => σ (e r))| ^ p ∂(Measure.pi fun _ : ι => ν ω) = A ω :=
        integral_pi_comp_injective (ν ω) he (fun a => |f ω a| ^ p)
          (hf.abs.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable
      have he2 : ∫ σ : ι → α, d (σ r₁) (σ r₂) ^ q ∂(Measure.pi fun _ : ι => ν ω) = B ω :=
        integral_pi_comp_injective (ν ω) hρ (fun τ : Fin 2 → α => d (τ 0) (τ 1) ^ q)
          (hd.aestronglyMeasurable.aemeasurable.pow_const q).aestronglyMeasurable
      simpa only [he1, he2] using hhold
  have hA_mem : MemLp (fun ω => A ω ^ (1 / p)) (ENNReal.ofReal p) P :=
    memLp_rpow_inv_of_integrable hp hA0 hfp_int
  have hB_mem : MemLp (fun ω => B ω ^ (1 / q)) (ENNReal.ofReal q) P :=
    memLp_rpow_inv_of_integrable hq hB0 hdq_int
  have hAB_int : Integrable (fun ω => A ω ^ (1 / p) * B ω ^ (1 / q)) P := by
    have := hpq.ennrealOfReal
    exact hA_mem.integrable_mul hB_mem
  calc ∫ ω, ∫ σ : ι → α, |f ω (fun r => σ (e r))| * d (σ r₁) (σ r₂)
          ∂(Measure.pi fun _ : ι => ν ω) ∂P
      ≤ ∫ ω, A ω ^ (1 / p) * B ω ^ (1 / q) ∂P :=
        integral_mono_of_nonneg
          (ae_of_all _ fun ω => integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (hd0 _ _))
          hAB_int hinner
    _ ≤ (∫ ω, (A ω ^ (1 / p)) ^ p ∂P) ^ (1 / p) * (∫ ω, (B ω ^ (1 / q)) ^ q ∂P) ^ (1 / q) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg hpq
          (ae_of_all _ fun ω => Real.rpow_nonneg (hA0 ω) _)
          (ae_of_all _ fun ω => Real.rpow_nonneg (hB0 ω) _) hA_mem hB_mem
    _ = _ := by
        simp only [one_div, Real.rpow_inv_rpow (hA0 _) hp.ne', Real.rpow_inv_rpow (hB0 _) hq.ne']

/-- **Endpoint `(1, ∞)` of Hölder for a random replica Gibbs law:** if `d ≤ Md` almost everywhere
under `P`-a.e. two-replica law and `f` is `L¹`, the expected pair average is at most the `L¹`
moment of `f` times `Md`. -/
theorem integral_integral_pair_holder_one_top
    {Ω α R ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R] [Fintype ι]
    (P : Measure Ω)
    (ν : Ω → Measure α) [∀ ω, IsProbabilityMeasure (ν ω)]
    {e : R → ι} (he : Function.Injective e) {r₁ r₂ : ι} (hr : r₁ ≠ r₂)
    {f : Ω → (R → α) → ℝ}
    {d : α → α → ℝ} (hd0 : ∀ a b, 0 ≤ d a b) (hdm : Measurable fun p : α × α => d p.1 p.2)
    {Md : ℝ}
    (hd_ae : ∀ᵐ ω ∂P, ∀ᵐ τ : Fin 2 → α ∂(Measure.pi fun _ : Fin 2 => ν ω), d (τ 0) (τ 1) ≤ Md)
    (hf1_mem : ∀ᵐ ω ∂P, Integrable (f ω) (Measure.pi fun _ : R => ν ω))
    (hf1_int : Integrable (fun ω => ∫ a, |f ω a| ∂(Measure.pi fun _ : R => ν ω)) P) :
    ∫ ω, ∫ σ : ι → α, |f ω (fun r => σ (e r))| * d (σ r₁) (σ r₂)
        ∂(Measure.pi fun _ : ι => ν ω) ∂P ≤
      (∫ ω, ∫ a : R → α, |f ω a| ∂(Measure.pi fun _ : R => ν ω) ∂P) * Md := by
  have hρ : Function.Injective (![r₁, r₂] : Fin 2 → ι) := Matrix.injective_pair_iff_ne.2 hr
  have hinner : ∀ᵐ ω ∂P,
      ∫ σ : ι → α, |f ω (fun r => σ (e r))| * d (σ r₁) (σ r₂) ∂(Measure.pi fun _ : ι => ν ω) ≤
        (∫ a : R → α, |f ω a| ∂(Measure.pi fun _ : R => ν ω)) * Md := by
    filter_upwards [hd_ae, hf1_mem] with ω hω hfi
    have hmp_ρ := measurePreserving_pi_comp_injective (ν ω) hρ
    have hd_ι_ae : ∀ᵐ σ : ι → α ∂(Measure.pi fun _ : ι => ν ω), d (σ r₁) (σ r₂) ≤ Md :=
      hmp_ρ.quasiMeasurePreserving.ae hω
    have hmp_e := measurePreserving_pi_comp_injective (ν ω) he
    have hf_ι : Integrable (fun σ : ι → α => |f ω (fun r => σ (e r))|)
        (Measure.pi fun _ : ι => ν ω) :=
      hmp_e.integrable_comp_of_integrable hfi.abs
    have hd_m : Measurable fun σ : ι → α => d (σ r₁) (σ r₂) :=
      hdm.comp (by fun_prop : Measurable fun σ : ι → α => (σ r₁, σ r₂))
    calc ∫ σ : ι → α, |f ω (fun r => σ (e r))| * d (σ r₁) (σ r₂) ∂(Measure.pi fun _ : ι => ν ω)
        ≤ ∫ σ : ι → α, |f ω (fun r => σ (e r))| * Md ∂(Measure.pi fun _ : ι => ν ω) := by
          refine integral_mono_ae
            ((hf_ι.bdd_mul_of_abs_le (C := Md) hd_m.aestronglyMeasurable
              (hd_ι_ae.mono fun σ hσ => by rw [abs_of_nonneg (hd0 _ _)]; exact hσ)).congr
              (ae_of_all _ fun σ => mul_comm _ _))
            (hf_ι.mul_const Md)
            (hd_ι_ae.mono fun σ hσ => mul_le_mul_of_nonneg_left hσ (abs_nonneg _))
      _ = (∫ a : R → α, |f ω a| ∂(Measure.pi fun _ : R => ν ω)) * Md := by
          rw [integral_mul_const, integral_pi_comp_injective (ν ω) he (fun a => |f ω a|)
            hfi.abs.aestronglyMeasurable]
  calc ∫ ω, ∫ σ : ι → α, |f ω (fun r => σ (e r))| * d (σ r₁) (σ r₂)
          ∂(Measure.pi fun _ : ι => ν ω) ∂P
      ≤ ∫ ω, (∫ a : R → α, |f ω a| ∂(Measure.pi fun _ : R => ν ω)) * Md ∂P :=
        integral_mono_of_nonneg
          (ae_of_all _ fun ω => integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (hd0 _ _))
          (hf1_int.mul_const Md) hinner
    _ = (∫ ω, ∫ a : R → α, |f ω a| ∂(Measure.pi fun _ : R => ν ω) ∂P) * Md :=
        integral_mul_const _ _

/-- **Endpoint `(∞, 1)` of Hölder for a random replica Gibbs law.** The pair average is bounded by
`Mf` times the first moment of `d` when the original observable has a.e. bound `Mf` and the
nonnegative pair function has integrable sections and an integrable disorder average. -/
theorem integral_integral_pair_holder_top_one
    {Ω α R ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R] [Fintype ι]
    (P : Measure Ω)
    (ν : Ω → Measure α) [∀ ω, IsProbabilityMeasure (ν ω)]
    {e : R → ι} (he : Function.Injective e) {r₁ r₂ : ι} (hr : r₁ ≠ r₂)
    {f : Ω → (R → α) → ℝ}
    (hf_m : ∀ᵐ ω ∂P, AEStronglyMeasurable (f ω) (Measure.pi fun _ : R => ν ω))
    {Mf : ℝ}
    (hf_ae : ∀ᵐ ω ∂P, ∀ᵐ a : R → α ∂(Measure.pi fun _ : R => ν ω), |f ω a| ≤ Mf)
    {d : α → α → ℝ} (hd0 : ∀ a b, 0 ≤ d a b)
    (hd_mem : ∀ᵐ ω ∂P, Integrable
      (fun τ : Fin 2 → α => d (τ 0) (τ 1)) (Measure.pi fun _ : Fin 2 => ν ω))
    (hd1_int : Integrable
      (fun ω => ∫ τ : Fin 2 → α, d (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => ν ω)) P) :
    ∫ ω, ∫ σ : ι → α, |f ω (fun r => σ (e r))| * d (σ r₁) (σ r₂)
        ∂(Measure.pi fun _ : ι => ν ω) ∂P ≤
      Mf * ∫ ω, ∫ τ : Fin 2 → α, d (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => ν ω) ∂P := by
  have hρ : Function.Injective (![r₁, r₂] : Fin 2 → ι) := Matrix.injective_pair_iff_ne.2 hr
  have hinner : ∀ᵐ ω ∂P,
      ∫ σ : ι → α, |f ω (fun r => σ (e r))| * d (σ r₁) (σ r₂) ∂(Measure.pi fun _ : ι => ν ω) ≤
        Mf * ∫ τ : Fin 2 → α, d (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => ν ω) := by
    filter_upwards [hf_ae, hf_m, hd_mem] with ω hω hfm hdi
    have hmp_e := measurePreserving_pi_comp_injective (ν ω) he
    have hf_ι_ae : ∀ᵐ σ : ι → α ∂(Measure.pi fun _ : ι => ν ω), |f ω (fun r => σ (e r))| ≤ Mf :=
      hmp_e.quasiMeasurePreserving.ae hω
    have hd_ι : Integrable (fun σ : ι → α => d (σ r₁) (σ r₂)) (Measure.pi fun _ => ν ω) := by
      have hmp := measurePreserving_pi_comp_injective (ν ω) hρ
      simpa [Function.comp_def] using hmp.integrable_comp_of_integrable hdi
    calc ∫ σ : ι → α, |f ω (fun r => σ (e r))| * d (σ r₁) (σ r₂) ∂(Measure.pi fun _ : ι => ν ω)
        ≤ ∫ σ : ι → α, Mf * d (σ r₁) (σ r₂) ∂(Measure.pi fun _ : ι => ν ω) := by
          refine integral_mono_ae
            (hd_ι.bdd_mul_of_abs_le (C := Mf)
              ((hfm.norm).comp_quasiMeasurePreserving hmp_e.quasiMeasurePreserving)
              (hf_ι_ae.mono fun σ hσ => by rw [abs_abs]; exact hσ))
            (hd_ι.const_mul Mf)
            (hf_ι_ae.mono fun σ hσ => mul_le_mul_of_nonneg_right hσ (hd0 _ _))
      _ = Mf * ∫ τ : Fin 2 → α, d (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => ν ω) := by
          rw [integral_const_mul]
          congr 1
          exact integral_pi_comp_injective (ν ω) hρ (fun τ => d (τ 0) (τ 1))
            hdi.aestronglyMeasurable
  calc ∫ ω, ∫ σ : ι → α, |f ω (fun r => σ (e r))| * d (σ r₁) (σ r₂)
          ∂(Measure.pi fun _ : ι => ν ω) ∂P
      ≤ ∫ ω, Mf * ∫ τ : Fin 2 → α, d (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => ν ω) ∂P :=
        integral_mono_of_nonneg
          (ae_of_all _ fun ω => integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (hd0 _ _))
          (hd1_int.const_mul Mf) hinner
    _ = Mf * ∫ ω, ∫ τ : Fin 2 → α, d (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => ν ω) ∂P :=
        integral_const_mul _ _

end MeasureTheory

namespace Finset

/-- The norm bound for the four groups with zero, one and two fresh replicas, for terms valued
in a real seminormed space. The original pairs are ordered and the diagonal is omitted. -/
theorem norm_replica_groups_le
    {E R : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype R] [DecidableEq R]
    (A : R → R → E) (B C : R → E) (D : E) {a b c d : ℝ}
    (ha0 : 0 ≤ a) (hA : ∀ i j, i ≠ j → ‖A i j‖ ≤ a)
    (hB : ∀ i, ‖B i‖ ≤ b) (hC : ∀ i, ‖C i‖ ≤ c) (hD : ‖D‖ ≤ d) :
    let n : ℝ := Fintype.card R
    ‖(∑ i, ∑ j ∈ univ.erase i, A i j) - n • ∑ i, B i - n • ∑ i, C i +
        (n * (n + 1)) • D‖ ≤ n ^ 2 * a + n ^ 2 * b + n ^ 2 * c + n * (n + 1) * d := by
  intro n
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hinner (i : R) : ‖∑ j ∈ univ.erase i, A i j‖ ≤ n * a := by
    refine (norm_sum_le_of_le _ fun j hj => hA i j (ne_of_mem_erase hj).symm).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have h : ((univ.erase i).card : ℝ) ≤ (Fintype.card R : ℝ) := by
      exact_mod_cast card_le_univ (univ.erase i)
    exact mul_le_mul_of_nonneg_right h ha0
  have hA' : ‖∑ i, ∑ j ∈ univ.erase i, A i j‖ ≤ n ^ 2 * a := by
    refine (norm_sum_le_of_le _ fun i _ => hinner i).trans ?_
    simp [n, sq, mul_assoc]
  have hBC (G : R → E) (k : ℝ) (hG : ∀ i, ‖G i‖ ≤ k) :
      ‖n • ∑ i, G i‖ ≤ n ^ 2 * k := by
    rw [norm_smul, Real.norm_of_nonneg hn]
    have : ‖∑ i, G i‖ ≤ n * k := by
      refine (norm_sum_le_of_le _ fun i _ => hG i).trans ?_
      simp [n]
    simpa only [sq, mul_assoc] using mul_le_mul_of_nonneg_left this hn
  have hn' : 0 ≤ n * (n + 1) := mul_nonneg hn (by positivity)
  have hD' : ‖(n * (n + 1)) • D‖ ≤ n * (n + 1) * d := by
    rw [norm_smul, Real.norm_of_nonneg hn']
    exact mul_le_mul_of_nonneg_left hD hn'
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add hA' (hBC B b hB))) (hBC C c hC))) hD')

/-- The absolute bound for the four groups with zero, one and two fresh replicas.
The original pairs are ordered and the diagonal is omitted. See `norm_replica_groups_le` for
terms valued in a normed space. -/
theorem abs_replica_groups_le
    {R : Type*} [Fintype R] [DecidableEq R]
    (A : R → R → ℝ) (B C : R → ℝ) (D : ℝ) {a b c d : ℝ}
    (ha0 : 0 ≤ a) (hA : ∀ i j, i ≠ j → |A i j| ≤ a)
    (hB : ∀ i, |B i| ≤ b) (hC : ∀ i, |C i| ≤ c) (hD : |D| ≤ d) :
    let n : ℝ := Fintype.card R
    |(∑ i, ∑ j ∈ univ.erase i, A i j) - n * ∑ i, B i - n * ∑ i, C i +
        n * (n + 1) * D| ≤ n ^ 2 * a + n ^ 2 * b + n ^ 2 * c + n * (n + 1) * d := by
  simpa only [Real.norm_eq_abs, smul_eq_mul] using norm_replica_groups_le A B C D ha0 hA hB hC hD

end Finset

namespace MeasureTheory

/-- The pair bound passes through two environment averages once the individual term and
its mixed moment are measurable for the product law. -/
theorem integrable_integral_pi_pair_mul_and_abs_le
    {Ω W α R ι : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace α]
    [Fintype R] [Fintype ι]
    (P : Measure Ω) [SFinite P] (Q : Measure W) [SFinite Q]
    (ν : Ω × W → Measure α) [∀ p, IsProbabilityMeasure (ν p)]
    {e : R → ι} (he : Function.Injective e) (i j : ι)
    {f : Ω × W → (R → α) → ℝ}
    (hf : ∀ᵐ p ∂P.prod Q, Integrable (f p) (Measure.pi fun _ : R => ν p))
    (hf₁ : Integrable (fun p => ∫ a, |f p a| ∂(Measure.pi fun _ : R => ν p)) (P.prod Q))
    {d : α → α → ℝ} (hd : Measurable fun a : α × α => d a.1 a.2)
    {L ε : ℝ} (hd0 : ∀ a b, 0 ≤ d a b) (hdL : ∀ a b, d a b ≤ L) (hε : 0 ≤ ε)
    (C : α → α → ℝ) (hC : ∀ a b, |C a b| ≤ d a b + ε)
    (H : Ω × W → (ι → α) → ℝ) {K : ℝ} (hK : 0 ≤ K) (hH : ∀ p σ, |H p σ| ≤ K)
    (hM : AEStronglyMeasurable (fun p => ∫ σ : ι → α,
      |f p (σ ∘ e)| * d (σ i) (σ j) ∂(Measure.pi fun _ : ι => ν p)) (P.prod Q))
    (hT : AEStronglyMeasurable (fun p => ∫ σ : ι → α,
      f p (σ ∘ e) * C (σ i) (σ j) * H p σ ∂(Measure.pi fun _ : ι => ν p)) (P.prod Q))
    {m : ℝ} (hm : ∫ p, ∫ σ : ι → α,
      |f p (σ ∘ e)| * d (σ i) (σ j) ∂(Measure.pi fun _ : ι => ν p) ∂P.prod Q ≤ m) :
    let T (p : Ω × W) :=
      ∫ σ : ι → α, f p (σ ∘ e) * C (σ i) (σ j) * H p σ ∂(Measure.pi fun _ : ι => ν p)
    Integrable (fun ω => ∫ w, T (ω, w) ∂Q) P ∧
      |∫ ω, ∫ w, T (ω, w) ∂Q ∂P| ≤
        K * (m + ε * ∫ p, ∫ a, |f p a| ∂(Measure.pi fun _ : R => ν p) ∂P.prod Q) := by
  intro T
  obtain ⟨hTi, hTd⟩ :=
    integral_pi_pair_mul_bound (P.prod Q) ν he i j hf hf₁ hd hd0 hdL hε C hC H hH hM
  have hint : Integrable T (P.prod Q) := hTi hT
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [← integral_prod T hint]
  exact hTd.trans (mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) hK)

/-- Bounding the individual integrals bounds the integral of their four-group combination. -/
theorem abs_integral_replica_groups_le
    {Ω R : Type*} [MeasurableSpace Ω] [Fintype R] [DecidableEq R] (P : Measure Ω)
    (A : R → R → Ω → ℝ) (B C : R → Ω → ℝ) (D : Ω → ℝ)
    (hAi : ∀ i j, i ≠ j → Integrable (A i j) P)
    (hBi : ∀ i, Integrable (B i) P) (hCi : ∀ i, Integrable (C i) P) (hDi : Integrable D P)
    {a b c d : ℝ} (ha0 : 0 ≤ a)
    (hA : ∀ i j, i ≠ j → |∫ ω, A i j ω ∂P| ≤ a)
    (hB : ∀ i, |∫ ω, B i ω ∂P| ≤ b) (hC : ∀ i, |∫ ω, C i ω ∂P| ≤ c)
    (hD : |∫ ω, D ω ∂P| ≤ d) :
    let n : ℝ := Fintype.card R
    |∫ ω, (∑ i, ∑ j ∈ Finset.univ.erase i, A i j ω) -
        n * (∑ i, B i ω) - n * (∑ i, C i ω) + n * (n + 1) * D ω ∂P| ≤
      n ^ 2 * a + n ^ 2 * b + n ^ 2 * c + n * (n + 1) * d := by
  intro n
  have hAx (i : R) : Integrable (fun ω => ∑ j ∈ Finset.univ.erase i, A i j ω) P :=
    integrable_finsetSum _ fun j hj => hAi i j (Finset.ne_of_mem_erase hj).symm
  have hA' := integrable_finsetSum Finset.univ (fun i _ => hAx i)
  have hB' := (integrable_finsetSum Finset.univ (fun i _ => hBi i)).const_mul n
  have hC' := (integrable_finsetSum Finset.univ (fun i _ => hCi i)).const_mul n
  have hAB : Integrable (fun ω => (∑ i, ∑ j ∈ Finset.univ.erase i, A i j ω) -
      n * (∑ i, B i ω)) P := hA'.sub hB'
  have hABC : Integrable (fun ω => (∑ i, ∑ j ∈ Finset.univ.erase i, A i j ω) -
      n * (∑ i, B i ω) - n * (∑ i, C i ω)) P := hAB.sub hC'
  rw [integral_add hABC (hDi.const_mul (n * (n + 1))),
    integral_sub hAB hC', integral_sub hA' hB',
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => hAx i),
    integral_finsetSum Finset.univ (fun i _ => hBi i),
    integral_finsetSum Finset.univ (fun i _ => hCi i)]
  have eqAx (i : R) :
      ∫ ω, (∑ j ∈ Finset.univ.erase i, A i j ω) ∂P =
        ∑ j ∈ Finset.univ.erase i, ∫ ω, A i j ω ∂P :=
    integral_finsetSum _ fun j hj => hAi i j (Finset.ne_of_mem_erase hj).symm
  simp_rw [eqAx]
  exact Finset.abs_replica_groups_le _ _ _ _ ha0 hA hB hC hD

/-- **Hölder bound for an environment-averaged pair average.** Let the kernel be
`C a b * W ω a b` with `|W| ≤ K` and `|C a b| ≤ d a b + ε` for a bounded nonnegative "distance"
`d`. For a bounded observable `F` of the replicas and conjugate exponents `p`, `q`,
`|𝔼 ⟨F · pd(C W)⟩| ≤ 2 n² K ((𝔼⟨|F|^p⟩)^{1/p} (𝔼⟨d^q⟩)^{1/q} + ε 𝔼⟨|F|⟩)`, where `d` is
averaged over two replicas. -/
theorem abs_integral_replicaPairAverage_tilted_mul_le {α Ω R : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] [Fintype R] [LinearOrder R] {μ : Measure α} [IsFiniteMeasure μ]
    {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω))) {P : Measure Ω} [IsFiniteMeasure P]
    {F : (R → α) → ℝ} (hF : Measurable F) {B : ℝ} (hFb : ∀ σ, |F σ| ≤ B)
    {C : α → α → ℝ} (hC : Measurable (Function.uncurry C)) {W : Ω → α → α → ℝ}
    (hW : Measurable fun p : Ω × (α × α) => W p.1 p.2.1 p.2.2) {K : ℝ}
    (hWb : ∀ ω a b, |W ω a b| ≤ K) {d : α → α → ℝ} (hd : Measurable (Function.uncurry d))
    (hd0 : ∀ a b, 0 ≤ d a b) {L : ℝ} (hdL : ∀ a b, d a b ≤ L) {ε : ℝ} (hε : 0 ≤ ε)
    (hCd : ∀ a b, |C a b| ≤ d a b + ε) (hK : 0 ≤ K) {p q : ℝ} (hpq : p.HolderConjugate q) :
    |∫ ω, replicaPairAverage (μ.tilted (E ω)) F (fun a b => C a b * W ω a b) ∂P| ≤
      2 * (Fintype.card R : ℝ) ^ 2 * K *
        ((∫ ω, ∫ σ, |F σ| ^ p ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P) ^ (1 / p) *
          (∫ ω, ∫ τ : Fin 2 → α, d (τ 0) (τ 1) ^ q
            ∂(Measure.pi fun _ : Fin 2 => μ.tilted (E ω)) ∂P) ^ (1 / q) +
          ε * ∫ ω, ∫ σ, |F σ| ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P) := by
  set ν : Ω → Measure α := fun ω => μ.tilted (E ω) with hν
  set e : R → Option (Option R) := fun r => some (some r) with he_def
  have he : Function.Injective e := (Option.some_injective _).comp (Option.some_injective R)
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hpair (i j : Option (Option R)) :
      Measurable fun z : Ω × (Option (Option R) → α) => (z.2 i, z.2 j) :=
    ((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  have hFe : Measurable fun z : Ω × (Option (Option R) → α) => F (fun r => z.2 (e r)) :=
    hF.comp (measurable_pi_iff.2 fun r => (measurable_pi_apply (e r)).comp measurable_snd)
  have hG (i j : Option (Option R)) : Measurable fun z : Ω × (Option (Option R) → α) =>
      F (fun r => z.2 (e r)) * (C (z.2 i) (z.2 j) * W z.1 (z.2 i) (z.2 j)) :=
    hFe.mul ((hC.comp (hpair i j)).mul (hW.comp (measurable_fst.prodMk (hpair i j))))
  have hGb (i j : Option (Option R)) (ω : Ω) (τ : Option (Option R) → α) :
      |F (fun r => τ (e r)) * (C (τ i) (τ j) * W ω (τ i) (τ j))| ≤ B * ((L + ε) * K) := by
    rw [abs_mul, abs_mul]
    have hCb : |C (τ i) (τ j)| ≤ L + ε := (hCd _ _).trans (add_le_add (hdL _ _) le_rfl)
    exact mul_le_mul (hFb _) (mul_le_mul hCb (hWb _ _ _) (abs_nonneg _)
      ((abs_nonneg _).trans hCb)) (by positivity) ((abs_nonneg _).trans (hFb fun r => τ (e r)))
  have h_in (i j : Option (Option R)) (ω : Ω) : Integrable (fun τ : Option (Option R) → α =>
      F (fun r => τ (some (some r))) * (C (τ i) (τ j) * W ω (τ i) (τ j)))
      (Measure.pi fun _ => ν ω) := by
    have hGs : Measurable fun τ : Option (Option R) → α =>
        F (fun r => τ (some (some r))) * (C (τ i) (τ j) * W ω (τ i) (τ j)) :=
      (hG i j).comp (f := fun τ : Option (Option R) → α => (ω, τ))
        (measurable_const.prodMk measurable_id)
    exact integrable_of_measurable_bound hGs (hGb i j ω)
  have h_out (i j : Option (Option R)) : Integrable (fun ω => ∫ τ : Option (Option R) → α,
      F (fun r => τ (some (some r))) * (C (τ i) (τ j) * W ω (τ i) (τ j))
        ∂(Measure.pi fun _ => ν ω)) P :=
    integrable_integral_pi_tilted hE (hG i j) (hGb i j)
  have hcomb := integral_replicaPairAverage_eq_combination P ν F
    (fun ω a b => C a b * W ω a b) h_in h_out
  dsimp only at hcomb
  rw [hcomb]
  -- the moments
  have hFabs : Measurable fun z : Ω × (R → α) => |F z.2| :=
    continuous_abs.measurable.comp (hF.comp measurable_snd)
  have hfi : ∀ᵐ ω ∂P, Integrable F (Measure.pi fun _ : R => ν ω) := ae_of_all _ fun ω => by
    exact integrable_of_measurable_bound hF hFb
  have hf₁ : Integrable (fun ω => ∫ a, |F a| ∂(Measure.pi fun _ : R => ν ω)) P :=
    integrable_integral_pi_tilted hE (G := fun _ a => |F a|) hFabs
      fun _ a => by rw [abs_abs]; exact hFb a
  have hfp_mem : ∀ᵐ ω ∂P, MemLp F (ENNReal.ofReal p) (Measure.pi fun _ : R => ν ω) :=
    ae_of_all _ fun ω => by
      exact MemLp.of_bound hF.aestronglyMeasurable B (ae_of_all _ fun σ => by
        simpa only [Real.norm_eq_abs] using hFb σ)
  have hfp_int : Integrable (fun ω => ∫ a, |F a| ^ p ∂(Measure.pi fun _ : R => ν ω)) P :=
    integrable_integral_pi_tilted hE (G := fun _ a => |F a| ^ p) (hFabs.pow_const p)
      fun _ a => by
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hFb a) hp.le
  have hd2 : Measurable fun z : Ω × (Fin 2 → α) => d (z.2 0) (z.2 1) :=
    hd.comp (f := fun z : Ω × (Fin 2 → α) => (z.2 0, z.2 1))
      (((measurable_pi_apply 0).comp measurable_snd).prodMk
      ((measurable_pi_apply 1).comp measurable_snd))
  have hdq_mem : ∀ᵐ ω ∂P, MemLp (fun τ : Fin 2 → α => d (τ 0) (τ 1)) (ENNReal.ofReal q)
      (Measure.pi fun _ : Fin 2 => ν ω) := ae_of_all _ fun ω => by
    have hdm : Measurable fun τ : Fin 2 → α => d (τ 0) (τ 1) :=
      hd.comp (f := fun τ : Fin 2 → α => (τ 0, τ 1))
        ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
    exact MemLp.of_bound hdm.aestronglyMeasurable L (ae_of_all _ fun τ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hd0 _ _)]; exact hdL _ _)
  have hdq_int : Integrable (fun ω => ∫ τ : Fin 2 → α, d (τ 0) (τ 1) ^ q
      ∂(Measure.pi fun _ : Fin 2 => ν ω)) P :=
    integrable_integral_pi_tilted hE (G := fun _ τ => d (τ 0) (τ 1) ^ q) (hd2.pow_const q)
      fun _ τ => by
        rw [abs_of_nonneg (Real.rpow_nonneg (hd0 _ _) _)]
        exact Real.rpow_le_rpow (hd0 _ _) (hdL _ _) hq.le
  -- one pair term
  have hT (i j : Option (Option R)) (hij : i ≠ j) :
      |∫ ω, ∫ τ : Option (Option R) → α, F (fun r => τ (some (some r))) *
          (C (τ i) (τ j) * W ω (τ i) (τ j)) ∂(Measure.pi fun _ => ν ω) ∂P| ≤
        K * ((∫ ω, ∫ σ, |F σ| ^ p ∂(Measure.pi fun _ : R => ν ω) ∂P) ^ (1 / p) *
          (∫ ω, ∫ τ : Fin 2 → α, d (τ 0) (τ 1) ^ q
            ∂(Measure.pi fun _ : Fin 2 => ν ω) ∂P) ^ (1 / q) +
          ε * ∫ ω, ∫ σ, |F σ| ∂(Measure.pi fun _ : R => ν ω) ∂P) := by
    have hM : AEStronglyMeasurable (fun ω => ∫ σ : Option (Option R) → α,
        |F (σ ∘ e)| * d (σ i) (σ j) ∂(Measure.pi fun _ => ν ω)) P :=
      (integrable_integral_pi_tilted hE
        (G := fun (_ : Ω) (σ : Option (Option R) → α) => |F (σ ∘ e)| * d (σ i) (σ j))
        ((continuous_abs.measurable.comp hFe).mul (hd.comp (hpair i j))) (M := B * L) fun _ σ => by
          rw [abs_mul, abs_abs, abs_of_nonneg (hd0 _ _)]
          exact mul_le_mul (hFb _) (hdL _ _) (hd0 _ _) ((abs_nonneg _).trans (hFb (σ ∘ e)))
        ).aestronglyMeasurable
    have hb := (integral_pi_pair_mul_bound P ν he i j (f := fun _ => F) hfi hf₁ hd hd0 hdL hε C
      hCd (fun ω σ => W ω (σ i) (σ j)) (fun ω σ => hWb ω _ _) hM).2
    have hh := integral_integral_pair_holder_prob P ν he hij (f := fun _ => F) hd0 hpq hfp_mem
      hfp_int hdq_mem hdq_int
    have heq : (∫ ω, ∫ τ : Option (Option R) → α, F (fun r => τ (some (some r))) *
        (C (τ i) (τ j) * W ω (τ i) (τ j)) ∂(Measure.pi fun _ => ν ω) ∂P) =
        ∫ ω, ∫ σ : Option (Option R) → α, F (σ ∘ e) * C (σ i) (σ j) * W ω (σ i) (σ j)
          ∂(Measure.pi fun _ => ν ω) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω =>
        integral_congr_ae (ae_of_all _ fun σ => (mul_assoc _ _ _).symm))
    rw [heq]
    exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add hh le_rfl) hK)
  refine (abs_replicaPairCombination_le_of_ne (U := fun i j : Option (Option R) =>
    ∫ ω, ∫ τ : Option (Option R) → α, F (fun r => τ (some (some r))) *
      (C (τ i) (τ j) * W ω (τ i) (τ j)) ∂(Measure.pi fun _ => ν ω) ∂P) id
    fun i j hij => hT i j hij).trans_eq ?_
  ring

end MeasureTheory
