/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATSolve
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCavityCovariance
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCovarianceRows
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.ReplicaAverage

/-!
# The cavity system for the powers of the overlap

For the SK model with `M = N + 1` spins, the averages
`ν((R₁₂ - q)^{p+1})`, `ν((R₁₂ - q)^p (R₁₃ - q))` and `ν((R₁₂ - q)^p (R₃₄ - q))` solve the linear
system of the covariances of the overlaps (Talagrand, Eqs. (1.231)-(1.233)) with source zero, up to
an error of the order `ν(|R₁₂ - q|^{p+2}) + M⁻¹ ν(|R₁₂ - q|^{p-1}) + M^{-p}`. If `1` is not an
eigenvalue of the matrix of the system, then the moment of order `p + 1` is bounded by this error.

## Main results

* `SpinGlasses.exists_forall_abs_sk_pow_row_le`: one row of the system.
* `SpinGlasses.exists_forall_sk_overlap_even_moment_le`: the bound for the even moments.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Sections 1.8 and 1.9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Real Matrix

namespace SpinGlasses

section PowerWeight

variable {N n : ℕ} {β h q : ℝ} {ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ}
  {ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ}

/-- If `f` and `g` differ by at most `A M⁻¹ (|R_{uv} - q|^k + M^{-k})`, then their averages differ
by at most `A M⁻¹ (ν(|R₁₂ - q|^k) + M^{-k})`. -/
private theorem abs_sk_avg_sub_avg_le_mul_pow (hν : skReplicaAverage% N β h ν n)
    (hν₂ : skReplicaAverage% N β h ν₂ 2) {u v : Fin n} (huv : u ≠ v) (k : ℕ) (A : ℝ)
    {f g : (Fin n → Fin (N + 1) → ℤˣ) → ℝ}
    (hfg : ∀ σ, |f σ - g σ| ≤ A * ((N + 1 : ℝ)⁻¹ * (|(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) =>
      (σ u i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ v i : ℝ)) - q| ^ k + (N + 1 : ℝ)⁻¹ ^ k))) :
    |ν f - ν g| ≤ A * ((N + 1 : ℝ)⁻¹ * (ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) =>
      (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ k) + (N + 1 : ℝ)⁻¹ ^ k)) := by
  obtain ⟨hadd, hsmul, -, hconst⟩ := sk_replica_avg_calculus N n β h ν hν
  refine (abs_sk_avg_sub_avg_le N n β h ν hν hfg).trans_eq ?_
  have hpair := sk_nu_pair_marginal N β h n ν hν ν₂ hν₂ huv fun x y =>
    |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (x i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (y i : ℝ)) - q| ^ k
  simp only [hsmul, hadd, hconst, hpair]

/-- **The effect of the last spin on the weight:** replacing `(R_{ac} - q)^{k+1}` by
`(R⁻_{ac} - q)^{k+1}` in the average with the factor `ε_xε_y - q`. -/
private theorem abs_sk_avg_last_spin_mul_pow_sub_le (hν : skReplicaAverage% N β h ν n)
    (hν₂ : skReplicaAverage% N β h ν₂ 2) (hq : q ∈ Set.Icc (0 : ℝ) 1) (x y : Fin n) {a c : Fin n}
    (hac : a ≠ c) (k : ℕ) :
    |ν (fun σ => (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ a i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ c i : ℝ)) - q) ^ (k + 1)) -
        ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ a i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ c i.castSucc : ℝ)) - q) ^ (k + 1) *
          (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q))| ≤
      2 * ((k + 1) * 2 ^ (k + 1)) * ((N + 1 : ℝ)⁻¹ * (ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ *
        ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ k) +
          (N + 1 : ℝ)⁻¹ ^ k)) := by
  refine abs_sk_avg_sub_avg_le_mul_pow hν hν₂ hac k _ fun σ => ?_
  rw [mul_comm (_ - q), ← sub_mul, mul_comm, mul_assoc]
  refine abs_mul_le_mul_of_abs_le (Int.abs_units_cast_mul_sub_le_two _ _ hq) ?_
  rw [abs_sub_comm]
  refine abs_pow_succ_sub_pow_succ_le_of_abs_sub_le ?_ k
  rw [sub_sub_sub_cancel_right]
  exact abs_cavity_overlap_sub_overlap_le N (σ a) (σ c)

/-- **From the overlaps without the last spin to the overlaps** in
`ν((R_{ac} - q)^{k+1} (R_{uv} - q))`. -/
private theorem abs_sk_avg_cavity_pow_mul_sub_le (hν : skReplicaAverage% N β h ν n)
    (hν₂ : skReplicaAverage% N β h ν₂ 2) (hq : q ∈ Set.Icc (0 : ℝ) 1) {a c : Fin n} (hac : a ≠ c)
    (u v : Fin n) (k : ℕ) :
    |ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ a i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ c i.castSucc : ℝ)) - q) ^ (k + 1) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ u i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ v i.castSucc : ℝ)) - q)) -
        ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ a i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ c i : ℝ)) - q) ^ (k + 1) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ u i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ v i : ℝ)) - q))| ≤
      (3 * ((k + 1) * 2 ^ (k + 1)) + 2) * ((N + 1 : ℝ)⁻¹ * (ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ *
        ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ k) +
          (N + 1 : ℝ)⁻¹ ^ k)) := by
  have hclose (σ : Fin n → Fin (N + 1) → ℤˣ) (u v : Fin n) :
      |(N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ u i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ v i.castSucc : ℝ)) - q - ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) =>
        (σ u i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ v i : ℝ)) - q)| ≤ (N + 1 : ℝ)⁻¹ := by
    rw [sub_sub_sub_cancel_right]
    exact abs_cavity_overlap_sub_overlap_le N (σ u) (σ v)
  have hbd (σ : Fin n → Fin (N + 1) → ℤˣ) (u v : Fin n) := abs_inv_mul_units_dotProduct_sub_le_two
    (c := (N : ℝ) + 1) (by simp) (abs_le.2 ⟨by linarith [hq.1], hq.2⟩ : |q| ≤ 1) (σ u) (σ v)
  exact abs_sk_avg_sub_avg_le_mul_pow hν hν₂ hac k _ fun σ =>
    abs_pow_succ_mul_sub_pow_succ_mul_le (inv_le_one_of_one_le₀ (by simp)) (hclose σ a c)
      (hclose σ u v) (hbd σ a c) (hbd σ u v) k

/-- **The moment in the Taylor step.** For the exponent `(k + 3) / (k + 1)`, the moment of
`(R⁻_{ac} - q)^{k+1} (ε_xε_y - q)` is of the order `ν(|R₁₂ - q|^{k+3}) + M^{-(k+3)}`. -/
private theorem sk_avg_abs_cavity_pow_mul_last_spin_rpow_le (hν : skReplicaAverage% N β h ν n)
    (hν₂ : skReplicaAverage% N β h ν₂ 2) (hq : q ∈ Set.Icc (0 : ℝ) 1) (x y : Fin n) {a c : Fin n}
    (hac : a ≠ c) (k : ℕ) :
    ν (fun σ => |((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ a i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ c i.castSucc : ℝ)) - q) ^ (k + 1) *
          (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q)| ^
        ((k + 1 + 2 : ℝ) / (k + 1))) ≤
      8 * (2 ^ (k + 2) * (ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ (k + 3)) + (N + 1 : ℝ)⁻¹ ^ (k + 3))) := by
  obtain ⟨-, hsmul, hmono, -⟩ := sk_replica_avg_calculus N n β h ν hν
  refine (hmono _ (fun σ => 8 * |(N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ a i.castSucc : ℝ)) ⬝ᵥ
      fun i : Fin N => (σ c i.castSucc : ℝ)) - q| ^ (k + 3)) fun σ => ?_).trans ?_
  · rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_pow, mul_comm]
    refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by norm_num)
    · calc _ ≤ (2 : ℝ) ^ ((k + 1 + 2 : ℝ) / (k + 1)) := Real.rpow_le_rpow (abs_nonneg _)
            (Int.abs_units_cast_mul_sub_le_two _ _ hq) (by positivity)
        _ ≤ (2 : ℝ) ^ (3 : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            rw [div_le_iff₀ (by positivity)]
            linarith [k.cast_nonneg (α := ℝ)]
        _ = 8 := by norm_num
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_natCast]
      congr 1
      push_cast
      field_simp
      ring
  · rw [hsmul]
    gcongr
    exact sk_avg_abs_cavity_overlap_sub_pow_le hν hν₂ hac (k + 3)

/-- **The moment in the comparison with the old spins.** For the exponent `(k + 3) / (k + 2)`, the
moment of `(R⁻_{ac} - q)^{k+1} (R⁻_{uv} - q)` is of the order
`ν(|R₁₂ - q|^{k+3}) + M^{-(k+3)}`. -/
private theorem sk_avg_abs_cavity_pow_mul_overlap_rpow_le (hν : skReplicaAverage% N β h ν n)
    (hν₂ : skReplicaAverage% N β h ν₂ 2) {a c u v : Fin n} (hac : a ≠ c) (huv : u ≠ v) (k : ℕ) :
    ν (fun σ => |((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ a i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ c i.castSucc : ℝ)) - q) ^ (k + 1) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ u i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ v i.castSucc : ℝ)) - q)| ^ ((k + 2 + 1 : ℝ) / (k + 2))) ≤
      2 * (2 ^ (k + 2) * (ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ (k + 3)) + (N + 1 : ℝ)⁻¹ ^ (k + 3))) := by
  obtain ⟨hadd, -, hmono, -⟩ := sk_replica_avg_calculus N n β h ν hν
  refine (hmono _ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ a i.castSucc : ℝ)) ⬝ᵥ
        fun i : Fin N => (σ c i.castSucc : ℝ)) - q| ^ (k + 3) +
      |(N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ u i.castSucc : ℝ)) ⬝ᵥ
        fun i : Fin N => (σ v i.castSucc : ℝ)) - q| ^ (k + 3)) fun σ => ?_).trans ?_
  · have h1 := Real.pow_mul_pow_rpow_div_le_add (k := k + 1) (l := 1)
      (abs_nonneg ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ a i.castSucc : ℝ)) ⬝ᵥ
        fun i : Fin N => (σ c i.castSucc : ℝ)) - q))
      (abs_nonneg ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ u i.castSucc : ℝ)) ⬝ᵥ
        fun i : Fin N => (σ v i.castSucc : ℝ)) - q)) (by lia) (k + 3)
    rw [pow_one, ← abs_pow, ← abs_mul] at h1
    convert h1 using 2
    push_cast
    ring
  · rw [hadd, two_mul]
    exact add_le_add (sk_avg_abs_cavity_overlap_sub_pow_le hν hν₂ hac (k + 3))
      (sk_avg_abs_cavity_overlap_sub_pow_le hν hν₂ huv (k + 3))

end PowerWeight

/-- The error of a row of the cavity system, with the two Hölder inequalities evaluated: `b = β²`,
`Δ = ν(|R₁₂ - q|^{k+3})`, `S` is the sum of the absolute values of the weights, and `c T` and `d T`
bound the two remaining errors. -/
private theorem row_error_le_mul {b B Δ T S c d : ℝ} (k : ℕ) (hb : 0 ≤ b) (hbB : b ≤ B)
    (hΔ : 0 ≤ Δ) (hΔT : Δ ≤ T) (hS : 0 ≤ S) (hd : 0 ≤ d) :
    c * T + 4 * 4 ^ 2 * (4 + 2) ^ 2 * b ^ 2 * Real.exp (4 * (4 + 4) ^ 2 * b) *
        ((8 * 2 ^ (k + 2) * T) ^ (1 / ((k + 1 + 2 : ℝ) / (k + 1))) *
          Δ ^ (1 / ((k + 1 + 2 : ℝ) / 2))) +
      S * (b * (2 * (4 + 2) ^ 2 * b * Real.exp (4 * (4 + 4) ^ 2 * b) *
        ((2 * 2 ^ (k + 2) * T) ^ (1 / ((k + 2 + 1 : ℝ) / (k + 2))) *
          Δ ^ (1 / ((k + 2 + 1 : ℝ) / 1))) + d * T)) ≤
    (c + 4 * 4 ^ 2 * (4 + 2) ^ 2 * B ^ 2 * Real.exp (4 * (4 + 4) ^ 2 * B) * (8 * 2 ^ (k + 2)) +
      S * (B * (2 * (4 + 2) ^ 2 * B * Real.exp (4 * (4 + 4) ^ 2 * B) * (2 * 2 ^ (k + 2)) + d))) *
        T := by
  have hT : 0 ≤ T := hΔ.trans hΔT
  have hB : 0 ≤ B := hb.trans hbB
  have hpr := Real.holderConjugate_add_div (a := k + 1) (b := 2) (by positivity) two_pos
  have hpr' := Real.holderConjugate_add_div (a := k + 2) (b := 1) (by positivity) one_pos
  have h2k : (1 : ℝ) ≤ 2 ^ (k + 2) := one_le_pow₀ one_le_two
  have h1 := rpow_mul_rpow_le_of_le hpr.one_div_nonneg hpr.symm.one_div_nonneg
    (hpr.one_div_add_one_div.trans (div_one 1)) (by positivity) le_rfl hΔ hΔT
    (show (1 : ℝ) ≤ 8 * 2 ^ (k + 2) by linarith)
  have h2 := rpow_mul_rpow_le_of_le hpr'.one_div_nonneg hpr'.symm.one_div_nonneg
    (hpr'.one_div_add_one_div.trans (div_one 1)) (by positivity) le_rfl hΔ hΔT
    (show (1 : ℝ) ≤ 2 * 2 ^ (k + 2) by linarith)
  calc _ ≤ c * T + 4 * 4 ^ 2 * (4 + 2) ^ 2 * B ^ 2 * Real.exp (4 * (4 + 4) ^ 2 * B) *
        (8 * 2 ^ (k + 2) * T) + S * (B * (2 * (4 + 2) ^ 2 * B * Real.exp (4 * (4 + 4) ^ 2 * B) *
          (2 * 2 ^ (k + 2) * T) + d * T)) := by gcongr
    _ = _ := by ring

/-- **A row of the system for the powers of the overlap.** Let `q` be a fixed point,
`q̂ = 𝔼 tanh⁴`, and `M = N + 1`. For `a ≠ c` among four replicas, the average
`ν((R₀₁ - q) (R_{ac} - q)^{k+1})` is `∑_j w_j b(c_j) ν((R_{ac} - q)^{k+1} (R_j - q))` up to an error
of at most `K (ν(|R₁₂ - q|^{k+3}) + M⁻¹ ν(|R₁₂ - q|^k) + M^{-(k+1)})`. The constant `K` depends only
on `k` and on an upper bound for `β²`. -/
theorem exists_forall_abs_sk_pow_row_le (B : ℝ) (k : ℕ) :
    ∃ K ≥ 0, ∀ {β h q qhat : ℝ}, β ^ 2 ≤ B →
      ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q →
      ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat →
      ∀ (N : ℕ) (e : Option (Option (Fin 4)) ≃ Fin (4 + 2))
      (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ), skReplicaAverage% N β h ν₂ 2 →
      ∀ (ν₄ : ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ), skReplicaAverage% N β h ν₄ 4 →
      ∀ (ν₆ : ((Fin (4 + 2) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ), skReplicaAverage% N β h ν₆ (4 + 2) →
      ∀ {a c : Fin 4}, a ≠ c →
      |ν₄ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ a i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ c i : ℝ)) - q) ^ (k + 1)) -
        ∑ j : SKCavityReplicaPair 4, skCavityReplicaPairWeight 4 j *
          (skCavityBCoef β q qhat (skCavityReplicaPairCoincidences (0 : Fin 4) 1 j) *
            ν₆ (fun τ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) =>
                  (τ (e (some (some a))) i : ℝ)) ⬝ᵥ
                fun i : Fin (N + 1) => (τ (e (some (some c))) i : ℝ)) - q) ^ (k + 1) *
              ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) =>
                  (τ (e (skCavityReplicaPairMap j).1) i : ℝ)) ⬝ᵥ
                fun i : Fin (N + 1) => (τ (e (skCavityReplicaPairMap j).2) i : ℝ)) - q)))| ≤
        K * (ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ (k + 3)) +
          (N + 1 : ℝ)⁻¹ * ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ k) + (N + 1 : ℝ)⁻¹ ^ (k + 1)) := by
  obtain ⟨B', hB', hBB⟩ : ∃ B' : ℝ, 0 ≤ B' ∧ B ≤ B' := ⟨max B 0, le_max_right _ _, le_max_left _ _⟩
  let c₁ : ℝ := (k + 1) * 2 ^ (k + 1)
  refine ⟨2 * c₁ + 4 * 4 ^ 2 * (4 + 2) ^ 2 * B' ^ 2 * Real.exp (4 * (4 + 4) ^ 2 * B') *
      (8 * 2 ^ (k + 2)) + (∑ j : SKCavityReplicaPair 4, |skCavityReplicaPairWeight 4 j|) * (B' *
        (2 * (4 + 2) ^ 2 * B' * Real.exp (4 * (4 + 4) ^ 2 * B') * (2 * 2 ^ (k + 2)) +
          (3 * c₁ + 2))),
    by positivity, fun {β h q qhat} hβ hfix hqhat N e ν₂ hν₂ ν₄ hν₄ ν₆ hν₆ {a c} hac => ?_⟩
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := fixedPoint_mem_Icc hfix
  set m : ℝ := (N + 1 : ℝ)⁻¹ with hm
  have hm0 : 0 < m := by positivity
  have hm1 : m ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  let D (n : ℕ) : ℝ := ν₂ fun σ => |m * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
    fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ n
  have hD (n : ℕ) : 0 ≤ D n := sk_avg_nonneg N β h 2 ν₂ hν₂ _ fun σ => by positivity
  set T : ℝ := D (k + 3) + m * D k + m ^ (k + 1) with hT
  have hmD : 0 ≤ m * D k := mul_nonneg hm0.le (hD k)
  have hm3 : m ^ (k + 3) ≤ m ^ (k + 1) := pow_le_pow_of_le_one hm0.le hm1 (by lia)
  have hT0 : 0 ≤ T := add_nonneg (add_nonneg (hD _) hmD) (by positivity)
  have hDT : D (k + 3) ≤ T := by linarith [pow_pos hm0 (k + 1)]
  have hT1 : D (k + 3) + m ^ (k + 3) ≤ T := by linarith
  have hT2 : m * (D k + m ^ k) ≤ T := by linarith [hD (k + 3), pow_succ' m k]
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hpr := Real.holderConjugate_add_div (a := k + 1) (b := 2) (by linarith) two_pos
  have hpr' := Real.holderConjugate_add_div (a := k + 2) (b := 1) (by linarith) one_pos
  have hso {u v : Fin 4} (huv : u ≠ v) : e (some (some u)) ≠ e (some (some v)) :=
    e.injective.ne (by simpa using huv)
  have key := abs_sk_weighted_row_sub_le N 4 β q h hfix qhat hqhat (fun t => (t - q) ^ (k + 1))
    (x := 0) (y := 1) (a := a) (b := c) (by decide) e ν₄ hν₄ ν₆ hν₆ ν₂ hν₂ hpr hpr' (S := 0)
    (ES := 2 * c₁ * T) (EC := (3 * c₁ + 2) * T) (Vf := 8 * 2 ^ (k + 2) * T)
    (Gb := 2 * 2 ^ (k + 2) * T)
    (by
      rw [sub_zero]
      refine (abs_sk_avg_last_spin_mul_pow_sub_le hν₄ hν₂ hq 0 1 hac k).trans ?_
      gcongr)
    ((sk_avg_abs_cavity_pow_mul_last_spin_rpow_le hν₄ hν₂ hq 0 1 hac k).trans (by
      rw [mul_assoc]
      gcongr))
    (fun j => (sk_avg_abs_cavity_pow_mul_overlap_rpow_le hν₆ hν₂ (hso hac)
      (e.injective.ne (skCavityReplicaPair_ne j)) k).trans (by
        rw [mul_assoc]
        gcongr))
    fun j => (abs_sk_avg_cavity_pow_mul_sub_le hν₆ hν₂ hq (hso hac) _ _ k).trans (by gcongr)
  rw [sub_zero] at key
  refine le_trans ?_ (row_error_le_mul k (sq_nonneg β) (hβ.trans hBB) (hD (k + 3)) hDT
    (by positivity) (by positivity))
  have e1 : 2 * ((k + 1 + 2 : ℝ) / 2) = ((k + 3 : ℕ) : ℝ) := by push_cast; ring
  have e2 : (k + 2 + 1 : ℝ) / 1 = ((k + 3 : ℕ) : ℝ) := by push_cast; ring
  simp only [e1, e2, Real.rpow_natCast, Nat.cast_ofNat, show β ^ 4 = (β ^ 2) ^ 2 by ring] at key ⊢
  exact key

/-- **The even moments of the overlap, up to the next odd moment.** Let `q` be a fixed point,
`q̂ = 𝔼 tanh⁴`, and `M = N + 1`. Then `ν((R₁₂ - q)^{2k+2})` is at most
`K (ν(|R₁₂ - q|^{2k+3}) + M⁻¹ ν(|R₁₂ - q|^{2k}) + M^{-(2k+1)})`. The constant `K` depends only on
`k`, on an upper bound for `β²`, and on a lower bound `δ > 0` for the absolute values of
`1 - β² (1 - 2q + q̂)` and `1 - β² (1 - 4q + 3q̂)`. -/
theorem exists_forall_sk_overlap_even_moment_le (B : ℝ) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ K > 0, ∀ {β h q qhat : ℝ}, β ^ 2 ≤ B →
      ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q →
      ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat →
      δ ≤ |1 - β ^ 2 * (1 - 2 * q + qhat)| → δ ≤ |1 - β ^ 2 * (1 - 4 * q + 3 * qhat)| →
      ∀ (N : ℕ) (ν : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ), skReplicaAverage% N β h ν 2 →
      ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ (2 * k + 2)) ≤
        K * (ν (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ (2 * k + 3)) +
          (N + 1 : ℝ)⁻¹ * ν (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ (2 * k)) + (N + 1 : ℝ)⁻¹ ^ (2 * k + 1)) := by
  obtain ⟨K, hK, hrow⟩ := exists_forall_abs_sk_pow_row_le B (2 * k)
  obtain ⟨B', hB', hBB⟩ : ∃ B' : ℝ, 0 ≤ B' ∧ B ≤ B' := ⟨max B 0, le_max_right _ _, le_max_left _ _⟩
  refine ⟨(16 / δ + (4 * B' / δ + 6 * (10 * B') / δ + 1) / δ) * (K + 1), by positivity,
    fun {β h q qhat} hβ hfix hqhat hD₁ hD₂ N ν₂ hν₂ => ?_⟩
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := fixedPoint_mem_Icc hfix
  obtain ⟨ν₃, hν₃⟩ : ∃ ν₃ : ((Fin 3 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ, skReplicaAverage% N β h ν₃ 3 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ν₄, hν₄⟩ : ∃ ν₄ : ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ, skReplicaAverage% N β h ν₄ 4 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ν₆, hν₆⟩ : ∃ ν₆ : ((Fin (4 + 2) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ,
    skReplicaAverage% N β h ν₆ (4 + 2) := ⟨_, fun _ => rfl⟩
  have e : Option (Option (Fin 4)) ≃ Fin (4 + 2) :=
    (Fintype.equivFin (Option (Option (Fin 4)))).trans (finCongr (by simp))
  obtain ⟨h0, h1, h2⟩ := abs_sk_weighted_system_sub_le N β q h qhat (fun t => (t - q) ^ (2 * k + 1))
    (fun _ => 0) e ν₂ hν₂ ν₃ hν₃ ν₄ hν₄ ν₆ hν₆ rfl rfl rfl fun {a c} hac => by
      simpa only [sub_zero] using hrow hβ hfix hqhat N e ν₂ hν₂ ν₄ hν₄ ν₆ hν₆ hac
  simp only [sub_zero] at h0 h1 h2
  have hb (c : ℕ) : |skCavityBCoef β q qhat c| ≤ B' := by
    rw [skCavityBCoef_def, abs_mul, abs_of_nonneg (sq_nonneg β)]
    exact (mul_le_of_le_one_right (sq_nonneg β) (abs_skCavityBUnscaled_le hq
      (hqhat ▸ integral_tanh_pow_mem_Icc (by decide) _) _)).trans
      (hβ.trans hBB)
  have e1 : skCavityBCoef β q qhat 2 - 2 * skCavityBCoef β q qhat 1 + skCavityBCoef β q qhat 0 =
      β ^ 2 * (1 - 2 * q + qhat) := by simp [skCavityBCoef_def, skCavityBUnscaled]; ring
  have e2 : skCavityBCoef β q qhat 2 - 4 * skCavityBCoef β q qhat 1 +
      3 * skCavityBCoef β q qhat 0 = β ^ 2 * (1 - 4 * q + 3 * qhat) := by
    simp [skCavityBCoef_def, skCavityBUnscaled]; ring
  have key := abs_le_of_atMatrix_rows hδ (by rwa [e1]) (by rwa [e2]) (hb 0)
    (G := 10 * B') (by
      have k1 := abs_le.1 (hb 1)
      have k0 := abs_le.1 (hb 0)
      exact abs_le.2 ⟨by linarith, by linarith⟩) h0 h1 h2
  refine (le_abs_self _).trans ?_
  simp only [pow_succ _ (2 * k + 1)]
  refine key.trans ?_
  rw [mul_assoc _ (K + 1)]
  have hnn (n : ℕ) := sk_avg_nonneg N β h 2 ν₂ hν₂ (fun σ => |(N + 1 : ℝ)⁻¹ *
    ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ n)
    fun σ => by positivity
  gcongr
  · exact add_nonneg (add_nonneg (hnn _) (mul_nonneg (by positivity) (hnn _))) (by positivity)
  · exact le_add_of_nonneg_right zero_le_one

end SpinGlasses
