/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.LevelSetFreeEnergy
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.TwoReplicaBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.SpinGlasses.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Localization of the overlap below the de Almeida–Thouless line

The two-replica bound of `SpinGlasses.integral_log_sum_exp_pair_le` holds for the pairs of spin
configurations with a fixed overlap `v`. If it is smaller than twice the free energy by `K (v -
q)²`, then two replicas have an overlap near `q`. This file proves the quantitative form, for a
finite system.

## Main declarations

* `SpinGlasses.integral_log_sum_exp_pair_add_overlap_sub_sq_le`: the free energy of two replicas
  with a reward for the distance of the overlap to `q`.
* `SpinGlasses.mul_integral_overlap_sub_sq_le`: the mean square of `R - q` under two replicas is
  bounded by the gap of the free energy, up to `log (N + 1) / (N θ) + 4 C θ`.
* `SpinGlasses.integral_real_overlap_sub_abs_ge_le_of_free_energy_le`: the exponential bound for the
  probability that `R` is far from `q`, from a bound for the free energy of two replicas.
* `SpinGlasses.exists_pos_forall_integral_real_overlap_sub_abs_ge_le`: the same bound with a rate
  that depends only on the constants.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace SpinGlasses

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The sum of two copies of a centered Gaussian field, as a field on the pairs of configurations.
Its second moments are at most four times those of the field. -/
private theorem hasGaussianLaw_pair_and_integral_sq_le {S Ω : Type*} [Finite S] [MeasurableSpace Ω]
    {P : Measure Ω} {H : S → Ω → ℝ} (hH : HasGaussianLaw (fun ω σ => H σ ω) P) {v : ℝ}
    (hv : ∀ σ, ∫ ω, H σ ω ^ 2 ∂P ≤ v) :
    HasGaussianLaw (fun ω (p : S × S) => H p.1 ω + H p.2 ω) P ∧
      ∀ p : S × S, ∫ ω, (H p.1 ω + H p.2 ω) ^ 2 ∂P ≤ 4 * v := by
  have := Fintype.ofFinite S
  refine ⟨hH.map_fun (ContinuousLinearMap.pi fun p : S × S =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) p.1 +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) p.2), fun p => ?_⟩
  have i1 := (hH.eval p.1).memLp_two
  have i2 := (hH.eval p.2).memLp_two
  calc ∫ ω, (H p.1 ω + H p.2 ω) ^ 2 ∂P ≤ ∫ ω, (2 * H p.1 ω ^ 2 + 2 * H p.2 ω ^ 2) ∂P :=
        integral_mono (i1.add i2).integrable_sq
          ((i1.integrable_sq.const_mul 2).add (i2.integrable_sq.const_mul 2)) fun ω => by
            dsimp only; nlinarith [sq_nonneg (H p.1 ω - H p.2 ω)]
    _ ≤ _ := by
        rw [integral_add (i1.integrable_sq.const_mul 2) (i2.integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul]
        linarith [hv p.1, hv p.2]

/-- The Gibbs measure on pairs of configurations and its free energy, for an energy that is a sum of
two terms. -/
private theorem pair_tilted_eq_map_and_log_sum_exp_eq {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (A B : S → ℝ) :
    (Measure.count.tilted fun p : S × S => A p.1 + A p.2 + (B p.1 + B p.2)) =
        (Measure.pi fun _ : Fin 2 => Measure.count.tilted fun σ => A σ + B σ).map
          (fun σ => (σ 0, σ 1)) ∧
      Real.log (∑ p : S × S, Real.exp (A p.1 + A p.2 + (B p.1 + B p.2))) =
        2 * Real.log (∑ σ, Real.exp (A σ + B σ)) := by
  refine ⟨by simp only [add_add_add_comm (A _) (A _), map_pi_fin_two_tilted,
    Measure.count_prod_count], ?_⟩
  simp only [add_add_add_comm (A _) (A _), Real.exp_add (A _ + B _), Fintype.sum_prod_type]
  rw [← Finset.sum_mul_sum, ← sq, Real.log_pow]
  norm_num

/-- **The free energy of two replicas with a reward for the overlap.** Let `H` be a centered
Gaussian field on the spin configurations with the covariance `a σ⬝τ + c (σ⬝τ)² / (2 N) + κ₀` and
variances at most `N C`, and let `h i` be the external field at the site `i`. Suppose that for every
overlap `v ∈ [-1, 1]` some choice of the parameters makes the two-replica bound
`SpinGlasses.pairGuerraBound`, averaged over the sites, at most `V - K (v - q)²`. Then, for
`0 < θ ≤ 1`, the mean free energy of two replicas with the additional energy `N K (R - q)²` is at
most `N V + log (N + 1) / θ + 4 N C θ`.

The overlap has `N + 1` values. This is the reason for the logarithmic term. -/
theorem integral_log_sum_exp_pair_add_overlap_sub_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : (ι → ℤˣ) → Ω → ℝ} {a c κ₀ : ℝ} (hc : 0 ≤ c)
    (hH : HasGaussianLaw (fun ω σ => H σ ω) P)
    (hH0 : ∀ σ, ∫ ω, H σ ω ∂P = 0)
    (hHc : ∀ σ τ : ι → ℤˣ, ∫ ω, H σ ω * H τ ω ∂P =
      a * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) + c / (2 * Fintype.card ι) *
        ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) ^ 2 + κ₀)
    {C : ℝ} (hC : ∀ σ, ∫ ω, H σ ω ^ 2 ∂P ≤ Fintype.card ι * C) (h : ι → ℝ) {q V K : ℝ}
    (hK : ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      ∃ u e d s₁ s₂ lam, 0 ≤ d ∧ e ^ 2 = 1 ∧ 0 ≤ q + e * u + d ∧ s₁ ^ 2 + s₂ ^ 2 = a + c * q ∧
        s₁ ^ 2 - s₂ ^ 2 = a + c * u ∧
          ∑ i, pairGuerraBound c (h i) q u e d s₁ s₂ lam (1 / 2) v ≤
            Fintype.card ι * (V - K * (v - q) ^ 2))
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∫ ω, Real.log (∑ p : (ι → ℤˣ) × (ι → ℤˣ), Real.exp (H p.1 ω + H p.2 ω +
        (∑ i, h i * ((p.1 i : ℤ) : ℝ) + ∑ i, h i * ((p.2 i : ℤ) : ℝ)) +
          Fintype.card ι * (K * ((Fintype.card ι : ℝ)⁻¹ * ((fun i => ((p.1 i : ℤ) : ℝ)) ⬝ᵥ
            fun i => ((p.2 i : ℤ) : ℝ)) - q) ^ 2))) ∂P ≤
      Fintype.card ι * V + Real.log (Fintype.card ι + 1) / θ + 4 * (Fintype.card ι * C) * θ := by
  have hP := hH.isProbabilityMeasure
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  let E : (ι → ℤˣ) → ℝ := fun σ => ∑ i, h i * ((σ i : ℤ) : ℝ)
  -- the number of sites where the two configurations differ
  let f : (ι → ℤˣ) × (ι → ℤˣ) → Fin (Fintype.card ι + 1) := fun p =>
    ⟨(Finset.univ.filter fun i => p.1 i ≠ p.2 i).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  let r : Fin (Fintype.card ι + 1) → ℝ := fun k => 1 - 2 * ((k : ℕ) : ℝ) / n
  have hr (p : (ι → ℤˣ) × (ι → ℤˣ)) :
      (fun i => ((p.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((p.2 i : ℤ) : ℝ)) = n * r (f p) := by
    rw [units_dotProduct_eq_card_sub_two_mul]
    simp only [r, f]
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hn0.ne']
  have hr1 (k : Fin (Fintype.card ι + 1)) : r k ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : ((k : ℕ) : ℝ) ≤ n := Nat.cast_le.2 (Nat.lt_succ_iff.1 k.isLt)
    have h2 : 2 * ((k : ℕ) : ℝ) / n ≤ 2 := by rw [div_le_iff₀ hn0]; linarith
    have h3 : 0 ≤ 2 * ((k : ℕ) : ℝ) / n := by positivity
    exact ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩
  obtain ⟨hg, hv⟩ := hasGaussianLaw_pair_and_integral_sq_le hH hC
  have key := integral_log_sum_exp_add_comp_le_of_forall_level hg hv (fun p => E p.1 + E p.2) f
    (fun k => n * (K * (r k - q) ^ 2)) (B := n * V) (fun k hk => by
      obtain ⟨u, e, d, s₁, s₂, lam, hd, he, hu, hs, hs', hB⟩ := hK (r k) (hr1 k)
      have h1 := integral_log_sum_exp_pair_le hc hH hH0 hHc hd he hu hs hs' (v := r k)
        (T := Finset.univ.filter fun p => f p = k)
        (by obtain ⟨p, rfl⟩ := hk; exact ⟨p, by simp⟩)
        (fun p hp => by rw [← (Finset.mem_filter.1 hp).2]; exact hr p) h lam
        (m := 1 / 2) (by norm_num) (by norm_num)
      simp only [Finset.sum_add_distrib, mul_add] at h1
      simp only [E]
      linarith) hθ hθ1
  have hr' (p : (ι → ℤˣ) × (ι → ℤˣ)) : r (f p) =
      n⁻¹ * ((fun i => ((p.1 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((p.2 i : ℤ) : ℝ)) := by
    rw [hr, inv_mul_cancel_left₀ hn0.ne']
  simp only [hr', Fintype.card_fin] at key
  push_cast at key
  exact key

/-- **Localization of the overlap from coercivity.** In the setting of
`SpinGlasses.integral_log_sum_exp_pair_add_overlap_sub_sq_le`, the overlap `R` of two replicas
satisfies `K 𝔼 ⟨(R - q)²⟩ ≤ V - 2 N⁻¹ 𝔼 log Z + log (N + 1) / (N θ) + 4 C θ`. -/
theorem mul_integral_overlap_sub_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : (ι → ℤˣ) → Ω → ℝ} {a c κ₀ : ℝ} (hc : 0 ≤ c)
    (hH : HasGaussianLaw (fun ω σ => H σ ω) P)
    (hH0 : ∀ σ, ∫ ω, H σ ω ∂P = 0)
    (hHc : ∀ σ τ : ι → ℤˣ, ∫ ω, H σ ω * H τ ω ∂P =
      a * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) + c / (2 * Fintype.card ι) *
        ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) ^ 2 + κ₀)
    {C : ℝ} (hC : ∀ σ, ∫ ω, H σ ω ^ 2 ∂P ≤ Fintype.card ι * C) (h : ι → ℝ) {q V K : ℝ}
    (hK : ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      ∃ u e d s₁ s₂ lam, 0 ≤ d ∧ e ^ 2 = 1 ∧ 0 ≤ q + e * u + d ∧ s₁ ^ 2 + s₂ ^ 2 = a + c * q ∧
        s₁ ^ 2 - s₂ ^ 2 = a + c * u ∧
          ∑ i, pairGuerraBound c (h i) q u e d s₁ s₂ lam (1 / 2) v ≤
            Fintype.card ι * (V - K * (v - q) ^ 2))
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    K * ∫ ω, ∫ σ : Fin 2 → (ι → ℤˣ), ((Fintype.card ι : ℝ)⁻¹ *
        ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ)) - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun σ : ι → ℤˣ =>
            H σ ω + ∑ i, h i * ((σ i : ℤ) : ℝ)) ∂P ≤
      V - 2 * ((Fintype.card ι : ℝ)⁻¹ *
          ∫ ω, Real.log (∑ σ : ι → ℤˣ, Real.exp (H σ ω + ∑ i, h i * ((σ i : ℤ) : ℝ))) ∂P) +
        Real.log (Fintype.card ι + 1) / (Fintype.card ι * θ) + 4 * C * θ := by
  have hn0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have h1 := integral_log_sum_exp_pair_add_overlap_sub_sq_le hc hH hH0 hHc hC h hK hθ hθ1
  have hg := (hasGaussianLaw_pair_and_integral_sq_le hH hC).1
  have hP := hg.isProbabilityMeasure
  have hE (p : (ι → ℤˣ) × (ι → ℤˣ)) : Integrable (fun ω => H p.1 ω + H p.2 ω +
      (∑ i, h i * ((p.1 i : ℤ) : ℝ) + ∑ i, h i * ((p.2 i : ℤ) : ℝ))) P :=
    (hg.eval p).integrable.add (integrable_const _)
  have h2 := integral_integral_tilted_le_integral_log_sum_exp_sub (fun p => (hE p).aemeasurable)
    (integrable_log_sum_exp hE) (b := fun _ p => Fintype.card ι * (K * ((Fintype.card ι : ℝ)⁻¹ *
      ((fun i => ((p.1 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((p.2 i : ℤ) : ℝ)) - q) ^ 2))
      fun p => integrable_const _
  have h3 := h2.trans (sub_le_sub_right h1 _)
  have hp (ω : Ω) := pair_tilted_eq_map_and_log_sum_exp_eq (fun σ => H σ ω)
    fun σ => ∑ i, h i * ((σ i : ℤ) : ℝ)
  have hi (Θ : (ι → ℤˣ) × (ι → ℤˣ) → ℝ) (μ : Measure (Fin 2 → ι → ℤˣ)) :
      ∫ p, Θ p ∂(μ.map fun σ => (σ 0, σ 1)) = ∫ σ, Θ (σ 0, σ 1) ∂μ :=
    integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable
  simp only [(hp _).1, (hp _).2, hi, integral_const_mul] at h3
  refine le_of_mul_le_mul_left (h3.trans_eq ?_) hn0
  field_simp
  ring

/-- **Exponential concentration of the overlap from the free energy of two replicas.** Let `H` be a
Gaussian field on the spin configurations with second moments at most `N C`, let `b` be any energy
without disorder, and let `D` be such
that the additional energy `N K (R - q)²`, `K > 0`, increases the mean free energy of two replicas
by at most `N D`. Then `𝔼 ⟨1{|R - q| ≥ ε}⟩ ≤ exp (- N (l (K ε² - D) - 16 C l²))` for `0 ≤ l ≤ 1` and
`ε ≥ 0`. -/
theorem integral_real_overlap_sub_abs_ge_le_of_free_energy_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : (ι → ℤˣ) → Ω → ℝ} (hH : HasGaussianLaw (fun ω σ => H σ ω) P) {C : ℝ}
    (hC : ∀ σ, ∫ ω, H σ ω ^ 2 ∂P ≤ Fintype.card ι * C) (b : (ι → ℤˣ) → ℝ) {q K D : ℝ} (hK0 : 0 < K)
    (hD : ∫ ω, Real.log (∑ p : (ι → ℤˣ) × (ι → ℤˣ), Real.exp (H p.1 ω + H p.2 ω +
        (b p.1 + b p.2) +
          Fintype.card ι * (K * ((Fintype.card ι : ℝ)⁻¹ * ((fun i => ((p.1 i : ℤ) : ℝ)) ⬝ᵥ
            fun i => ((p.2 i : ℤ) : ℝ)) - q) ^ 2))) ∂P -
      2 * ∫ ω, Real.log (∑ σ : ι → ℤˣ, Real.exp (H σ ω + b σ)) ∂P ≤
        Fintype.card ι * D)
    {ε l : ℝ} (hε : 0 ≤ ε) (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    ∫ ω, (Measure.pi fun _ : Fin 2 => Measure.count.tilted fun σ : ι → ℤˣ =>
        H σ ω + b σ).real {σ | ε ≤ |(Fintype.card ι : ℝ)⁻¹ *
          ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ)) - q|} ∂P ≤
      Real.exp (-(Fintype.card ι * (l * (K * ε ^ 2 - D) - 16 * C * l ^ 2))) := by
  have hn0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨hg, hv⟩ := hasGaussianLaw_pair_and_integral_sq_le hH hC
  have hp (ω : Ω) := pair_tilted_eq_map_and_log_sum_exp_eq (fun σ => H σ ω)
    b
  have h2 := integral_tilted_real_setOf_le_le_exp hg hv
    (fun p => b p.1 + b p.2)
    (fun p => Fintype.card ι * (K * ((Fintype.card ι : ℝ)⁻¹ *
      ((fun i => ((p.1 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((p.2 i : ℤ) : ℝ)) - q) ^ 2))
    (Δ := Fintype.card ι * D) (by simpa only [(hp _).2, integral_const_mul] using hD)
    (Fintype.card ι * (K * ε ^ 2)) hl hl1
  refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans_le (h2.trans_eq (by ring_nf))
  rw [(hp ω).1, map_measureReal_apply (measurable_of_finite _) (Set.toFinite _).measurableSet]
  congr 1
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  rw [mul_le_mul_iff_right₀ hn0, mul_le_mul_iff_right₀ hK0, ← sq_abs (_ - q),
    pow_le_pow_iff_left₀ hε (abs_nonneg _) two_ne_zero]

/-- **Exponential concentration of the overlap, with a rate that depends only on the constants.**
For `K > 0`, `ε > 0` and `C` there is `c > 0` with the following property. Let `H` be a Gaussian
field on the configurations of `n` spins with second moments at most `n C`, and suppose that the
additional energy `n K (R - q)²` increases the mean free energy of two replicas by at most
`n K ε² / 2`. Then `𝔼 ⟨1{|R - q| ≥ ε}⟩ ≤ exp (- c n)`. -/
theorem exists_pos_forall_integral_real_overlap_sub_abs_ge_le {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (C : ℝ) :
    ∃ c > 0, ∀ {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω]
      {P : Measure Ω} {H : (ι → ℤˣ) → Ω → ℝ}, HasGaussianLaw (fun ω σ => H σ ω) P →
      (∀ σ, ∫ ω, H σ ω ^ 2 ∂P ≤ Fintype.card ι * C) → ∀ (b : (ι → ℤˣ) → ℝ) (q : ℝ),
      ∫ ω, Real.log (∑ p : (ι → ℤˣ) × (ι → ℤˣ), Real.exp (H p.1 ω + H p.2 ω +
          (b p.1 + b p.2) +
            Fintype.card ι * (K * ((Fintype.card ι : ℝ)⁻¹ * ((fun i => ((p.1 i : ℤ) : ℝ)) ⬝ᵥ
              fun i => ((p.2 i : ℤ) : ℝ)) - q) ^ 2))) ∂P -
        2 * ∫ ω, Real.log (∑ σ : ι → ℤˣ, Real.exp (H σ ω + b σ)) ∂P ≤
          Fintype.card ι * (K * ε ^ 2 / 2) →
      ∫ ω, (Measure.pi fun _ : Fin 2 => Measure.count.tilted fun σ : ι → ℤˣ =>
          H σ ω + b σ).real {σ | ε ≤ |(Fintype.card ι : ℝ)⁻¹ *
            ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ)) - q|} ∂P ≤
        Real.exp (-(c * Fintype.card ι)) := by
  obtain ⟨l, hl, hl1, hlC⟩ : ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ (64 * |C| + 1) * l ≤ K * ε ^ 2 :=
    ⟨min 1 (K * ε ^ 2 / (64 * |C| + 1)), by positivity, min_le_left _ _,
      (le_div_iff₀' (by positivity)).1 (min_le_right _ _)⟩
  refine ⟨l * (K * ε ^ 2) / 4, by positivity, fun {ι Ω} _ _ _ _ P H hH hC b q hD => ?_⟩
  refine (integral_real_overlap_sub_abs_ge_le_of_free_energy_le hH hC b hK hD hε.le hl.le
    hl1).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  rw [mul_comm]
  gcongr
  have h1 : 64 * C * l ≤ K * ε ^ 2 := le_trans (by nlinarith [le_abs_self C]) hlC
  nlinarith [mul_le_mul_of_nonneg_left h1 hl.le]

end SpinGlasses
