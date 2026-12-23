/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.LevelSetFreeEnergy
public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.Coercivity

/-!
# Localization of the overlap below the de Almeida–Thouless line

The two-replica bound of `SpinGlasses.integral_log_sum_exp_pair_le` holds for the pairs of spin
configurations with a fixed overlap `v`. If it is smaller than twice the free energy by `K (v -
q)²`, then two replicas have an overlap near `q`. This file proves the quantitative form, for a
finite system.

## Main declaration

* `SpinGlasses.mul_integral_overlap_sub_sq_le`: the mean square of `R - q` under two replicas is
  bounded by the gap of the free energy, up to `log (N + 1) / (N θ) + 4 C θ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace SpinGlasses

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Localization of the overlap from coercivity.** Let `H` be a centered Gaussian field on the
spin configurations with the covariance `a σ⬝τ + c (σ⬝τ)² / (2 N) + κ₀` and variances at most `N C`,
and let `h` be an external field. Suppose that for every overlap `v ∈ [-1, 1]` some choice of the
parameters makes the two-replica bound `SpinGlasses.pairGuerraBound` at most `V - K (v - q)²`. Then,
for `0 < θ ≤ 1`, the overlap `R` of two replicas satisfies
`K 𝔼 ⟨(R - q)²⟩ ≤ V - 2 N⁻¹ 𝔼 log Z + log (N + 1) / (N θ) + 4 C θ`.

The overlap has `N + 1` values. This is the reason for the logarithmic term. -/
theorem mul_integral_overlap_sub_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : (ι → ℤˣ) → Ω → ℝ} {a c κ₀ : ℝ} (hc : 0 ≤ c) (hH : HasGaussianLaw (fun ω σ => H σ ω) P)
    (hH0 : ∀ σ, ∫ ω, H σ ω ∂P = 0)
    (hHc : ∀ σ τ : ι → ℤˣ, ∫ ω, H σ ω * H τ ω ∂P =
      a * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) + c / (2 * Fintype.card ι) *
        ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) ^ 2 + κ₀)
    {C : ℝ} (hC : ∀ σ, ∫ ω, H σ ω ^ 2 ∂P ≤ Fintype.card ι * C) (h : ℝ) {q V K : ℝ}
    (hK : ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      ∃ u e d s₁ s₂ lam, 0 ≤ d ∧ e ^ 2 = 1 ∧ 0 ≤ q + e * u + d ∧ s₁ ^ 2 + s₂ ^ 2 = a + c * q ∧
        s₁ ^ 2 - s₂ ^ 2 = a + c * u ∧
          pairGuerraBound c h q u e d s₁ s₂ lam (1 / 2) v ≤ V - K * (v - q) ^ 2)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    K * ∫ ω, ∫ σ : Fin 2 → (ι → ℤˣ), ((Fintype.card ι : ℝ)⁻¹ *
        ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ)) - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun σ : ι → ℤˣ =>
            H σ ω + h * ∑ i, ((σ i : ℤ) : ℝ)) ∂P ≤
      V - 2 * ((Fintype.card ι : ℝ)⁻¹ *
          ∫ ω, Real.log (∑ σ : ι → ℤˣ, Real.exp (H σ ω + h * ∑ i, ((σ i : ℤ) : ℝ))) ∂P) +
        Real.log (Fintype.card ι + 1) / (Fintype.card ι * θ) + 4 * C * θ := by
  have hP := hH.isProbabilityMeasure
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  let E : (ι → ℤˣ) → ℝ := fun σ => h * ∑ i, ((σ i : ℤ) : ℝ)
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
  have hg : HasGaussianLaw (fun ω (p : (ι → ℤˣ) × (ι → ℤˣ)) => H p.1 ω + H p.2 ω) P :=
    hH.map_fun (ContinuousLinearMap.pi fun p : (ι → ℤˣ) × (ι → ℤˣ) =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι → ℤˣ => ℝ) p.1 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι → ℤˣ => ℝ) p.2)
  have hv (p : (ι → ℤˣ) × (ι → ℤˣ)) : ∫ ω, (H p.1 ω + H p.2 ω) ^ 2 ∂P ≤ 4 * (n * C) := by
    have i1 := (hH.eval p.1).memLp_two
    have i2 := (hH.eval p.2).memLp_two
    calc ∫ ω, (H p.1 ω + H p.2 ω) ^ 2 ∂P ≤ ∫ ω, (2 * H p.1 ω ^ 2 + 2 * H p.2 ω ^ 2) ∂P :=
          integral_mono (i1.add i2).integrable_sq
            ((i1.integrable_sq.const_mul 2).add (i2.integrable_sq.const_mul 2)) fun ω => by
              dsimp only; nlinarith [sq_nonneg (H p.1 ω - H p.2 ω)]
      _ ≤ _ := by
          rw [integral_add (i1.integrable_sq.const_mul 2) (i2.integrable_sq.const_mul 2),
            integral_const_mul, integral_const_mul]
          linarith [hC p.1, hC p.2]
  have key := integral_integral_tilted_comp_le_of_forall_level hg hv (fun p => E p.1 + E p.2) f
    (fun k => n * (K * (r k - q) ^ 2)) (B := n * V) (fun k hk => by
      obtain ⟨u, e, d, s₁, s₂, lam, hd, he, hu, hs, hs', hB⟩ := hK (r k) (hr1 k)
      have h1 := integral_log_sum_exp_pair_le hc hH hH0 hHc hd he hu hs hs' (v := r k)
        (T := Finset.univ.filter fun p => f p = k)
        (by obtain ⟨p, rfl⟩ := hk; exact ⟨p, by simp⟩)
        (fun p hp => by rw [← (Finset.mem_filter.1 hp).2]; exact hr p) h lam
        (m := 1 / 2) (by norm_num) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left hB hn0.le
      simp only [Finset.sum_add_distrib, mul_add] at h1
      simp only [E]
      linarith) hθ hθ1
  -- the two replicas are independent
  have hsq (ω : Ω) : ∑ p : (ι → ℤˣ) × (ι → ℤˣ), Real.exp (H p.1 ω + H p.2 ω + (E p.1 + E p.2)) =
      (∑ σ, Real.exp (H σ ω + E σ)) * ∑ σ, Real.exp (H σ ω + E σ) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [← Real.exp_add, add_add_add_comm]
  have hrep (ω : Ω) : ∫ p, n * (K * (r (f p) - q) ^ 2)
      ∂Measure.count.tilted (fun p : (ι → ℤˣ) × (ι → ℤˣ) => H p.1 ω + H p.2 ω + (E p.1 + E p.2)) =
      n * (K * ∫ σ : Fin 2 → (ι → ℤˣ), (n⁻¹ *
        ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ)) - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun σ => H σ ω + E σ)) := by
    rw [integral_const_mul, integral_const_mul, integral_pi_fin_two_count_tilted
      (fun σ => H σ ω + E σ) (fun σ τ => (n⁻¹ *
        ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) - q) ^ 2),
      integral_count_tilted_smul, hsq, Fintype.sum_prod_type]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun τ _ => ?_))
    rw [hr (σ, τ), inv_mul_cancel_left₀ hn0.ne', smul_eq_mul, add_add_add_comm (H _ ω),
      Real.exp_add (H _ ω + E _), mul_div_mul_comm]
  have hlog (ω : Ω) : Real.log (∑ p : (ι → ℤˣ) × (ι → ℤˣ),
      Real.exp (H p.1 ω + H p.2 ω + (E p.1 + E p.2))) =
      2 * Real.log (∑ σ, Real.exp (H σ ω + E σ)) := by
    rw [hsq, ← sq, Real.log_pow]
    norm_num
  simp only [hrep, hlog] at key
  rw [integral_const_mul, integral_const_mul, integral_const_mul, Fintype.card_fin] at key
  push_cast at key
  rw [← hn] at key
  refine le_of_mul_le_mul_left (key.trans_eq ?_) hn0
  simp only [E]
  field_simp

end SpinGlasses
