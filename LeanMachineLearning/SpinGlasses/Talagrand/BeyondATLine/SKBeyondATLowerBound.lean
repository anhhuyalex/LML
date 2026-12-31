/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKSecondMoment
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.InvNat
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.ReplicaAverage

/-!
# Beyond the AT line: the deduction of Proposition 1.9.2 from Lemma 1.9.4 (Talagrand, Section 1.9)

This file contains the real-variable part of Section 1.9 and nothing about the SK model.  The
SK-specific input, Lemma 1.9.4 (the second-moment identities (1.275)/(1.276) with the remainder
(1.277)), is a *hypothesis* here.

* `average_abs_pow_succ_le_add_indicator`: the averaged form of the inequality (1.270),
  `ν(|X|^(n+1)) ≤ t ν(|X|^n) + A^(n+1) ν(1{t ≤ |X|})` for `|X| ≤ A`.
* `indicator_lower_bound_of_cubic`: from `δ ν(X²) ≤ ν(|X|³)` to the lower bound (1.271),
  `ν(1{|X| ≥ δ/2}) ≥ (δ/16) ν(X²)`, for any positive linear functional `ν` (an average).
* `exists_cubic_lower_bounds`: the deduction of (1.269) from (1.275)/(1.276): if the rectangular
  second moment is nonnegative, its leading term `(4/M) a/(1 - β² a)` is negative (which is what
  `β² a > 1` means), and the remainders are at most `K (M^{-3/2} + ν|R-q|³)`, then
  `ν|R-q|³ ≥ δ ν(R-q)² ≥ δ²/M` for large `M`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 1.9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Real Matrix Topology

namespace SpinGlasses

/-- **An absolute moment against the previous one, up to a tail** (Eq. (1.270)). Let `ν` be an
average (additive, homogeneous and monotone) and `|X| ≤ A`. Then
`ν(|X|^(n+1)) ≤ t ν(|X|^n) + A^(n+1) ν(1{t ≤ |X|})` for `t ≥ 0`. -/
theorem average_abs_pow_succ_le_add_indicator {Ω : Type*} (ν : (Ω → ℝ) → ℝ)
    (hadd : ∀ f g : Ω → ℝ, ν (fun ω => f ω + g ω) = ν f + ν g)
    (hsmul : ∀ (c : ℝ) (f : Ω → ℝ), ν (fun ω => c * f ω) = c * ν f)
    (hmono : ∀ f g : Ω → ℝ, (∀ ω, f ω ≤ g ω) → ν f ≤ ν g) (X : Ω → ℝ) {A : ℝ}
    (hX : ∀ ω, |X ω| ≤ A) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ν (fun ω => |X ω| ^ (n + 1)) ≤
      t * ν (fun ω => |X ω| ^ n) + A ^ (n + 1) * ν (fun ω => if t ≤ |X ω| then 1 else 0) := by
  rw [← hsmul, ← hsmul, ← hadd]
  exact hmono _ _ fun ω => abs_pow_succ_le_add_indicator ht (hX ω) n

/-- **From (1.269) to (1.271).**  Let `ν` be an average (additive, homogeneous, monotone,
and `ν 1 = 1` on bounded observables) and `X` a function with `|X| ≤ 2`.  If
`δ ν(X²) ≤ ν(|X|³)`, then `ν(1{|X| ≥ δ/2}) ≥ (δ/16) ν(X²)`. -/
theorem indicator_lower_bound_of_cubic {Ω : Type*} (ν : (Ω → ℝ) → ℝ)
    (hadd : ∀ f g : Ω → ℝ, ν (fun ω => f ω + g ω) = ν f + ν g)
    (hsmul : ∀ (c : ℝ) (f : Ω → ℝ), ν (fun ω => c * f ω) = c * ν f)
    (hmono : ∀ f g : Ω → ℝ, (∀ ω, f ω ≤ g ω) → ν f ≤ ν g) (X : Ω → ℝ) (hX : ∀ ω, |X ω| ≤ 2) {δ : ℝ}
    (hδ : 0 < δ) (h : δ * ν (fun ω => X ω ^ 2) ≤ ν (fun ω => |X ω| ^ 3)) :
    δ / 16 * ν (fun ω => X ω ^ 2) ≤ ν (fun ω => if δ / 2 ≤ |X ω| then 1 else 0) := by
  have h1 := average_abs_pow_succ_le_add_indicator ν hadd hsmul hmono X hX (half_pos hδ).le 2
  simp only [sq_abs] at h1
  linarith

/-- **Eq. (1.271) for the SK model.**  On the `N + 1`-spin system with two replicas, if
`δ ν((R₁₂ - q)²) ≤ ν(|R₁₂ - q|³)` (the first inequality of (1.269)) and `|q| ≤ 1`, then
`ν(1{|R₁₂ - q| ≥ δ/2}) ≥ (δ/16) ν((R₁₂ - q)²)`. -/
theorem sk_indicator_lower_bound_of_cubic (N : ℕ) (β h q δ : ℝ) (hq : |q| ≤ 1) (hδ : 0 < δ)
    (ν : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν : skReplicaAverage% N β h ν 2)
    (hcubic : δ * ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2) ≤
      ν (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3)) :
    δ / 16 * ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2) ≤
      ν (fun σ => if δ / 2 ≤ |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| then 1 else 0) := by
  refine indicator_lower_bound_of_cubic ν (sk_replica_avg_add N 2 β h ν hν)
    (sk_replica_avg_smul N 2 β h ν hν) (fun f g hfg => sk_replica_avg_mono N 2 β h ν hν f g hfg)
    (fun σ => (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q)
    (fun σ => abs_inv_mul_units_dotProduct_sub_le_two (by simp) hq (σ 0) (σ 1)) hδ hcubic

/-- **Proposition 1.9.2 from Lemma 1.9.4.**  Let `S₂ N = ν((R-q)²)`, `S₃ N = ν(|R-q|³)` and `T N`
be the rectangular second moment on the system with `M = N + 1` spins.  Suppose

* `0 ≤ T N`, and `T N` is `(4/M) a/(1 - β² a)` up to a remainder, with `a > 0` and `β² a > 1`
  (the identity (1.275) beyond the AT line);
* `S₂ N` is `V / M` up to a remainder (the identity (1.276), `V / M = A² + 2B² + C²`);
* the remainders are at most `K (M^{-3/2} + S₃ N)` (Eq. (1.277));
* `0 ≤ S₃ N ≤ 2 S₂ N` (as `|R-q| ≤ 2`).

Then there are `δ > 0` and `N₀` with `δ S₂ N ≤ S₃ N` and `δ / M ≤ S₂ N` for all `N ≥ N₀`; in
particular `S₃ N ≥ δ S₂ N ≥ δ²/M`, which is (1.269). -/
theorem exists_cubic_lower_bounds {β a K V : ℝ} (ha : 0 < a) (hβa : 1 < β ^ 2 * a) (hK : 0 < K)
    {S₂ S₃ T : ℕ → ℝ} (hT0 : ∀ N, 0 ≤ T N)
    (hT : ∀ N : ℕ, |T N - 4 / ((N : ℝ) + 1) * (a / (1 - β ^ 2 * a))| ≤
      K * ((Real.sqrt ((N : ℝ) + 1))⁻¹ ^ 3 + S₃ N))
    (hS₂ : ∀ N : ℕ, |S₂ N - V / ((N : ℝ) + 1)| ≤ K * ((Real.sqrt ((N : ℝ) + 1))⁻¹ ^ 3 + S₃ N))
    (hS₃ : ∀ N, 0 ≤ S₃ N) (hS₃₂ : ∀ N, S₃ N ≤ 2 * S₂ N) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      δ * S₂ N ≤ S₃ N ∧ δ / ((N : ℝ) + 1) ≤ S₂ N := by
  have hb : 0 < β ^ 2 * a - 1 := sub_pos.2 hβa
  obtain ⟨c, hc⟩ : ∃ c, c = 4 * a / (β ^ 2 * a - 1) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ by positivity
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ N ≥ N₀, K * (Real.sqrt ((N : ℝ) + 1))⁻¹ ≤ c / 2 := by
    simpa only [div_eq_mul_inv] using eventually_atTop.1
      ((tendsto_const_div_sqrt_natCast_add K 1).eventually_le_const (half_pos hc0))
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * K * |V| / c + 2 * K := ⟨_, rfl⟩
  have hD0 : 0 < D := hD ▸ by positivity
  refine ⟨min D⁻¹ (c / (4 * K)), by positivity, N₀, fun N hN => ?_⟩
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  -- the remainder `K M^{-3/2}` is at most `c / (2 M)`
  have hx : K * (Real.sqrt ((N : ℝ) + 1))⁻¹ ^ 3 ≤ c / 2 / ((N : ℝ) + 1) := by
    calc _ = K * (Real.sqrt ((N : ℝ) + 1))⁻¹ / Real.sqrt ((N : ℝ) + 1) ^ 2 := by ring
      _ ≤ _ := by
        rw [Real.sq_sqrt hM.le]
        exact div_le_div_of_nonneg_right (hN₀ N hN) hM.le
  -- so the negative leading term of `T N ≥ 0` gives `c / (2 M) ≤ K S₃`
  have h1 : c / 2 / ((N : ℝ) + 1) ≤ K * S₃ N := by
    have h2 : 4 / ((N : ℝ) + 1) * (a / (1 - β ^ 2 * a)) = -(2 * (c / 2 / ((N : ℝ) + 1))) := by
      rw [hc, ← neg_sub, div_neg]
      field_simp
    linarith [(abs_le.1 (hT N)).2, hT0 N]
  have h3 : S₂ N ≤ D * S₃ N := by
    have h4 : |V| / ((N : ℝ) + 1) ≤ 2 * K * |V| / c * S₃ N := by
      calc |V| / ((N : ℝ) + 1) = 2 * |V| / c * (c / 2 / ((N : ℝ) + 1)) := by field_simp
        _ ≤ 2 * |V| / c * (K * S₃ N) := by gcongr
        _ = _ := by ring
    have h5 : V / ((N : ℝ) + 1) ≤ |V| / ((N : ℝ) + 1) := by gcongr; exact le_abs_self V
    rw [hD]
    linarith [(abs_le.1 (hS₂ N)).2]
  have hS : 0 ≤ S₂ N := by linarith [hS₃ N, hS₃₂ N]
  constructor
  · calc min D⁻¹ (c / (4 * K)) * S₂ N ≤ D⁻¹ * (D * S₃ N) := by gcongr; exact min_le_left _ _
      _ = S₃ N := inv_mul_cancel_left₀ hD0.ne' _
  · calc min D⁻¹ (c / (4 * K)) / ((N : ℝ) + 1) ≤ c / (4 * K) / ((N : ℝ) + 1) := by
          gcongr; exact min_le_right _ _
      _ = (c / 2 / ((N : ℝ) + 1)) / (2 * K) := by field_simp; norm_num
      _ ≤ K * (2 * S₂ N) / (2 * K) := by gcongr; exact h1.trans (by gcongr; exact hS₃₂ N)
      _ = S₂ N := by field_simp

end SpinGlasses
