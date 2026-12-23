/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATSolve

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

/-- **A row of the system for the powers of the overlap.** Let `q` be a fixed point,
`q̂ = 𝔼 tanh⁴`, and `M = N + 1`. For `a ≠ c` among four replicas, the average
`ν((R₀₁ - q) (R_{ac} - q)^{k+1})` is `∑_j w_j b(c_j) ν((R_{ac} - q)^{k+1} (R_j - q))` up to an error
of at most `K (ν(|R₁₂ - q|^{k+3}) + M⁻¹ ν(|R₁₂ - q|^k) + M^{-(k+1)})`. The constant `K` depends only
on `k` and on an upper bound for `β²`. -/
theorem exists_forall_abs_sk_pow_row_le (B : ℝ) (k : ℕ) :
    ∃ K ≥ 0, ∀ {β h q qhat : ℝ} (_ : β ^ 2 ≤ B)
      (_ : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
      (_ : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
      (N : ℕ) (e : Option (Option (Fin 4)) ≃ Fin (4 + 2))
      (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (_ : skReplicaAverage% N β h ν₂ 2)
      (ν₄ : ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (_ : skReplicaAverage% N β h ν₄ 4)
      (ν₆ : ((Fin (4 + 2) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (_ : skReplicaAverage% N β h ν₆ (4 + 2))
      {a c : Fin 4} (_ : a ≠ c),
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
      (8 * 2 ^ (k + 3)) + (∑ j : SKCavityReplicaPair 4, |skCavityReplicaPairWeight 4 j|) * (B' *
        (2 * (4 + 2) ^ 2 * B' * Real.exp (4 * (4 + 4) ^ 2 * B') * (2 * 2 ^ (k + 3)) +
          (3 * c₁ + 2))),
    by positivity, fun {β h q qhat} hβ hfix hqhat N e ν₂ hν₂ ν₄ hν₄ ν₆ hν₆ {a c} hac => ?_⟩
  have hβ' : β ^ 2 ≤ B' := hβ.trans hBB
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := fixedPoint_mem_Icc hfix
  have hqhat01 : qhat ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hqhat ▸ integral_nonneg fun x => by positivity,
      (qhat_le_of_fixedPoint β q h qhat hfix hqhat).trans hq.2⟩
  set m : ℝ := (N + 1 : ℝ)⁻¹ with hm
  have hm0 : 0 < m := by positivity
  have hm1 : m ≤ 1 := inv_le_one_of_one_le₀ (by linarith [N.cast_nonneg (α := ℝ)])
  let D (n : ℕ) : ℝ := ν₂ fun σ => |m * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
    fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ n
  have hD (n : ℕ) : 0 ≤ D n := sk_avg_nonneg N β h 2 ν₂ hν₂ _ fun σ => by positivity
  change _ ≤ _ * (D (k + 3) + m * D k + m ^ (k + 1))
  set T : ℝ := D (k + 3) + m * D k + m ^ (k + 1) with hT
  have hmD : 0 ≤ m * D k := mul_nonneg hm0.le (hD k)
  have hm3 : m ^ (k + 3) ≤ m ^ (k + 1) := pow_le_pow_of_le_one hm0.le hm1 (by lia)
  have hT0 : 0 ≤ T := add_nonneg (add_nonneg (hD _) hmD) (by positivity)
  have hDT : D (k + 3) ≤ T := by linarith [pow_pos hm0 (k + 1)]
  have hT1 : D (k + 3) + m ^ (k + 3) ≤ T := by linarith
  have hT2 : m * (D k + m ^ k) ≤ T := by linarith [hD (k + 3), pow_succ' m k]
  -- the averages of the powers of one overlap, with and without the last spin
  have hmarg {n : ℕ} {ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ} (hν : skReplicaAverage% N β h ν n)
      {u v : Fin n} (huv : u ≠ v) (l : ℕ) :
      ν (fun σ => |m * ((fun i : Fin (N + 1) => (σ u i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ v i : ℝ)) - q| ^ l) = D l :=
    sk_nu_pair_marginal N β h n ν hν ν₂ hν₂ huv fun x y => |m * ((fun i : Fin (N + 1) =>
      (x i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (y i : ℝ)) - q| ^ l
  have hclose {n : ℕ} (σ : Fin n → Fin (N + 1) → ℤˣ) (u v : Fin n) :
      |m * ((fun i : Fin N => (σ u i.castSucc : ℝ)) ⬝ᵥ fun i : Fin N => (σ v i.castSucc : ℝ)) - q -
        (m * ((fun i : Fin (N + 1) => (σ u i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ v i : ℝ)) - q)| ≤
          m := by
    rw [sub_sub_sub_cancel_right]
    exact abs_cavity_overlap_sub_overlap_le N (σ u) (σ v)
  have hbd {n : ℕ} (σ : Fin n → Fin (N + 1) → ℤˣ) (u v : Fin n) :
      |m * ((fun i : Fin (N + 1) => (σ u i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ v i : ℝ)) - q| ≤ 2 :=
    abs_inv_mul_units_dotProduct_sub_le_two (c := (N : ℝ) + 1) (by simp)
      (abs_le.2 ⟨by linarith [hq.1], hq.2⟩) (σ u) (σ v)
  have hpow {n : ℕ} {ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ} (hν : skReplicaAverage% N β h ν n)
      {u v : Fin n} (huv : u ≠ v) :
      ν (fun σ => |m * ((fun i : Fin N => (σ u i.castSucc : ℝ)) ⬝ᵥ
        fun i : Fin N => (σ v i.castSucc : ℝ)) - q| ^ (k + 3)) ≤ 2 ^ (k + 3) * T := by
    obtain ⟨hadd, hsmul, hmono, hconst⟩ := sk_replica_avg_calculus N n β h ν hν
    have h1 := hmono _ _ fun σ => abs_pow_le_of_abs_sub_le (hclose σ u v) (k + 3)
    rw [hsmul, hadd, hconst, hmarg hν huv] at h1
    exact h1.trans (mul_le_mul (pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)) hT1
      (add_nonneg (hD _) (by positivity)) (by positivity))
  have hdiff {n : ℕ} {ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ} (hν : skReplicaAverage% N β h ν n)
      {u v : Fin n} (huv : u ≠ v) (A : ℝ) (hA : 0 ≤ A) :
      ν (fun σ => A * (m * (|m * ((fun i : Fin (N + 1) => (σ u i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ v i : ℝ)) - q| ^ k + m ^ k))) ≤ A * T := by
    obtain ⟨hadd, hsmul, -, hconst⟩ := sk_replica_avg_calculus N n β h ν hν
    rw [hsmul, hsmul, hadd, hconst, hmarg hν huv]
    gcongr
  have hc₁ : 0 ≤ c₁ := by positivity
  -- the conjugate exponents
  have hpr : (((k + 3 : ℕ) : ℝ) / ((k + 1 + 0 : ℕ) : ℝ)).HolderConjugate ((k + 3 : ℕ) / 2) := by
    refine Real.holderConjugate_iff.2 ⟨?_, ?_⟩
    · rw [one_lt_div (by positivity)]; push_cast; linarith
    · push_cast; field_simp; ring
  have hpr' : (((k + 3 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ)).HolderConjugate (k + 3 : ℕ) := by
    refine Real.holderConjugate_iff.2 ⟨?_, ?_⟩
    · rw [one_lt_div (by positivity)]; push_cast; linarith
    · push_cast; field_simp; ring
  have hso {u v : Fin 4} (huv : u ≠ v) : e (some (some u)) ≠ e (some (some v)) :=
    e.injective.ne (by simpa using huv)
  have key := abs_sk_weighted_row_sub_le N 4 β q h hfix qhat hqhat hqhat01
    (fun t => (t - q) ^ (k + 1)) (x := 0) (y := 1) (a := a) (b := c) (by decide) e ν₄ hν₄ ν₆ hν₆ ν₂
    hν₂ hpr hpr' (S := 0) (ES := 2 * c₁ * T) (EC := (3 * c₁ + 2) * T) (Vf := 8 * 2 ^ (k + 3) * T)
    (Gb := 2 * 2 ^ (k + 3) * T) ?_ ?_ ?_ ?_
  · have h1 := rpow_mul_rpow_le_of_le hpr.one_div_nonneg hpr.symm.one_div_nonneg
      (hpr.one_div_add_one_div.trans (div_one 1)) (by positivity) le_rfl (hD (k + 3)) hDT
      (show (1 : ℝ) ≤ 8 * 2 ^ (k + 3) by linarith [one_le_pow₀ (n := k + 3) (one_le_two (α := ℝ))])
    have h2 := rpow_mul_rpow_le_of_le hpr'.one_div_nonneg hpr'.symm.one_div_nonneg
      (hpr'.one_div_add_one_div.trans (div_one 1)) (by positivity) le_rfl (hD (k + 3)) hDT
      (show (1 : ℝ) ≤ 2 * 2 ^ (k + 3) by linarith [one_le_pow₀ (n := k + 3) (one_le_two (α := ℝ))])
    have h3 : 0 ≤ (8 * 2 ^ (k + 3) * T) ^ (1 / (((k + 3 : ℕ) : ℝ) / ((k + 1 + 0 : ℕ) : ℝ))) *
        D (k + 3) ^ (1 / (((k + 3 : ℕ) : ℝ) / 2)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (hD _) _)
    have h4 : 0 ≤ (2 * 2 ^ (k + 3) * T) ^ (1 / (((k + 3 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ))) *
        D (k + 3) ^ (1 / ((k + 3 : ℕ) : ℝ)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (hD _) _)
    rw [sub_zero] at key
    simp only [mul_div_cancel₀ _ (two_ne_zero (α := ℝ)), Real.rpow_natCast] at key
    refine key.trans ?_
    rw [show β ^ 4 = (β ^ 2) ^ 2 by ring]
    calc _ ≤ 2 * c₁ * T + 4 * ((4 : ℕ) : ℝ) ^ 2 * (((4 : ℕ) : ℝ) + 2) ^ 2 * B' ^ 2 *
          Real.exp (4 * (((4 : ℕ) : ℝ) + 4) ^ 2 * B') * (8 * 2 ^ (k + 3) * T) +
          (∑ j : SKCavityReplicaPair 4, |skCavityReplicaPairWeight 4 j|) * (B' *
            (2 * (((4 : ℕ) : ℝ) + 2) ^ 2 * B' * Real.exp (4 * (((4 : ℕ) : ℝ) + 4) ^ 2 * B') *
              (2 * 2 ^ (k + 3) * T) + (3 * c₁ + 2) * T)) := by
          gcongr
      _ = _ := by push_cast; ring
  · -- the effect of the last spin on the weight
    rw [sub_zero]
    refine (abs_sk_avg_sub_avg_le N 4 β h ν₄ hν₄ fun σ => ?_).trans
      (hdiff hν₄ hac (2 * c₁) (by positivity))
    rw [mul_comm (_ - q), ← sub_mul, mul_comm, mul_assoc]
    refine abs_mul_le_mul_of_abs_le (Int.abs_units_cast_mul_sub_le_two _ _ hq) ?_
    rw [abs_sub_comm]
    exact abs_pow_succ_sub_pow_succ_le_of_abs_sub_le (hclose σ a c) k
  · -- the moment in the Taylor step
    obtain ⟨-, hsmul, hmono, -⟩ := sk_replica_avg_calculus N 4 β h ν₄ hν₄
    refine (hmono _ (fun σ => 8 * |m * ((fun i : Fin N => (σ a i.castSucc : ℝ)) ⬝ᵥ
        fun i : Fin N => (σ c i.castSucc : ℝ)) - q| ^ (k + 3)) fun σ => ?_).trans ?_
    · have h2 := Real.pow_mul_pow_rpow_div_le_add (abs_nonneg (m * ((fun i : Fin N =>
        (σ a i.castSucc : ℝ)) ⬝ᵥ fun i : Fin N => (σ c i.castSucc : ℝ)) - q)) le_rfl
        (k := k + 1) (l := 0) (by lia) (k + 3)
      rw [pow_zero, mul_one, zero_pow (by lia)] at h2
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_pow, mul_comm]
      refine mul_le_mul ?_ (h2.trans_eq (add_zero _)) (by positivity) (by norm_num)
      calc _ ≤ (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / ((k + 1 + 0 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (abs_nonneg _) (Int.abs_units_cast_mul_sub_le_two _ _ hq)
              hpr.nonneg
        _ ≤ (2 : ℝ) ^ (3 : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            rw [div_le_iff₀ (by positivity)]
            push_cast
            linarith [k.cast_nonneg (α := ℝ)]
        _ = 8 := by norm_num
    · rw [hsmul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpow hν₄ hac) (by norm_num)
  · -- the moment in the comparison with the old spins
    intro j
    obtain ⟨hadd, -, hmono, -⟩ := sk_replica_avg_calculus N (4 + 2) β h ν₆ hν₆
    refine (hmono _ (fun σ => |m * ((fun i : Fin N =>
        (σ (e (some (some a))) i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ (e (some (some c))) i.castSucc : ℝ)) - q| ^ (k + 3) +
        |m * ((fun i : Fin N => (σ (e (skCavityReplicaPairMap j).1) i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ (e (skCavityReplicaPairMap j).2) i.castSucc : ℝ)) - q| ^ (k + 3))
        fun σ => ?_).trans ?_
    · have h2 := Real.pow_mul_pow_rpow_div_le_add (k := k + 1) (l := 1)
        (abs_nonneg (m * ((fun i : Fin N => (σ (e (some (some a))) i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ (e (some (some c))) i.castSucc : ℝ)) - q))
        (abs_nonneg (m * ((fun i : Fin N => (σ (e (skCavityReplicaPairMap j).1) i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ (e (skCavityReplicaPairMap j).2) i.castSucc : ℝ)) - q))
        (by lia) (k + 3)
      rwa [pow_one, ← abs_pow, ← abs_mul] at h2
    · rw [hadd, mul_assoc, two_mul]
      exact add_le_add (hpow hν₆ (hso hac)) (hpow hν₆ (e.injective.ne (skCavityReplicaPair_ne j)))
  · -- from the overlaps without the last spin to the overlaps
    intro j
    refine (abs_sk_avg_sub_avg_le N (4 + 2) β h ν₆ hν₆ fun σ => ?_).trans
      (hdiff hν₆ (hso hac) (3 * c₁ + 2) (by positivity))
    have k1 := hclose σ (e (some (some a))) (e (some (some c)))
    have k2 := hclose σ (e (skCavityReplicaPairMap j).1) (e (skCavityReplicaPairMap j).2)
    have k3 := hbd σ (e (some (some a))) (e (some (some c)))
    have k4 := hbd σ (e (skCavityReplicaPairMap j).1) (e (skCavityReplicaPairMap j).2)
    exact abs_pow_succ_mul_sub_pow_succ_mul_le hm1 k1 k2 k3 k4 k

/-- **The even moments of the overlap, up to the next odd moment.** Let `q` be a fixed point,
`q̂ = 𝔼 tanh⁴`, and `M = N + 1`. Then `ν((R₁₂ - q)^{2k+2})` is at most
`K (ν(|R₁₂ - q|^{2k+3}) + M⁻¹ ν(|R₁₂ - q|^{2k}) + M^{-(2k+1)})`. The constant `K` depends only on
`k`, on an upper bound for `β²`, and on a lower bound `δ > 0` for the absolute values of
`1 - β² (1 - 2q + q̂)` and `1 - β² (1 - 4q + 3q̂)`. -/
theorem exists_forall_sk_overlap_even_moment_le (B : ℝ) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ K > 0, ∀ {β h q qhat : ℝ} (_ : β ^ 2 ≤ B)
      (_ : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
      (_ : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
      (_ : δ ≤ |1 - β ^ 2 * (1 - 2 * q + qhat)|) (_ : δ ≤ |1 - β ^ 2 * (1 - 4 * q + 3 * qhat)|)
      (N : ℕ) (ν : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (_ : skReplicaAverage% N β h ν 2),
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
  have hqhat01 : qhat ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hqhat ▸ integral_nonneg fun x => by positivity,
      (qhat_le_of_fixedPoint β q h qhat hfix hqhat).trans hq.2⟩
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
    exact (mul_le_of_le_one_right (sq_nonneg β) (abs_skCavityBUnscaled_le hq hqhat01 _)).trans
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
