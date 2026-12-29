/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.CavityPath
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCavityCovariance
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.ProductExpansion
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCavityDecoupledMonomials
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted

/-!
# Fresh-replica contractions of two factors

The factors of the mixed moments of Section 1.10 are encoded by two flags `(L, S)`: `(true, true)`
is a pair factor `T_{ℓℓ'}`, `(true, false)` a single factor `T_ℓ` and `(false, false)` the global
factor `T`. Each factor has two fresh replicas of its own. The last-site part of a factor is a
combination of four products of two spins, so at the decoupled endpoint the product of two factors
contracts to a double sum of the coefficients `b(c)` of Lemma 1.8.2, where `c` counts coincidences
of replicas (`sk_cavity_decoupled_endpoint_pair_cov_lincomb`). This sum is computed once for all
flags in `flagged_coincidence_sum`: a pair factor contracts only with a pair factor of the same
labels, with coefficient `b(2) - 2 b(1) + b(0) = 1 - 2q + q̂` (Eq. (1.312)), and a single factor
only with a single factor of the same label, with coefficient `b(1) - b(0) = q - q̂` (Eq. (1.316)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **The two flagged replicas of a factor are distinct.** For the four Boolean-flagged choices
of a pair of replicas in a fresh-replica expansion (original label `a`, `b` when the flag is on,
the fresh replica of `j` otherwise), the two replicas never coincide. This is the distinctness
hypothesis `a ≠ b` of Eq. (1.297) for the rewritten factor. -/
theorem flagged_pair_ne {R J : Type*} (a b : R) (j : J) (L S : Bool)
    (hab : L = true → S = true → a ≠ b) (i : Bool × Bool) :
    (if L && i.1 then (Sum.inl a : R ⊕ (J ⊕ J)) else .inr (.inl j)) ≠
      (if S && i.2 then .inl b else .inr (.inr j)) := by
  rcases i with ⟨i, k⟩
  cases L <;> cases S <;> cases i <;> cases k <;> simp_all

/-- **The last-site part of a flagged factor as a combination of centered spin pairs.** The constant
`q` drops out when a flag is on. -/
theorem sum_flagged_spin_pairs {R J : Type*} (ε : R ⊕ (J ⊕ J) → ℤˣ) (a b : R) (j : J) (L S : Bool)
    (q : ℝ) :
    (∑ i : Bool × Bool, ((if L then if i.1 then 1 else -1 else if i.1 then 1 else 0) *
        (if S then if i.2 then 1 else -1 else if i.2 then 1 else 0)) *
      ((ε (if L && i.1 then .inl a else .inr (.inl j)) : ℝ) *
        (ε (if S && i.2 then .inl b else .inr (.inr j)) : ℝ) - q)) =
      (if L then (ε (.inl a) : ℝ) - (ε (.inr (.inl j)) : ℝ) else (ε (.inr (.inl j)) : ℝ)) *
        (if S then (ε (.inl b) : ℝ) - (ε (.inr (.inr j)) : ℝ) else (ε (.inr (.inr j)) : ℝ)) -
      if L || S then 0 else q := by
  simpa using sum_centered_pairs_eq_fresh_overlap (fun (s : ℤˣ) (_ : Unit) => (s : ℝ)) ε a b j L S
    1 q

/-- The last-site part of a flagged factor is at most `4` in absolute value. -/
theorem abs_flagged_factor_le (L S : Bool) (x y z w : ℤˣ) :
    |(if L then (x : ℝ) - (y : ℝ) else (y : ℝ)) *
      (if S then (z : ℝ) - (w : ℝ) else (w : ℝ))| ≤ 4 := by
  have h (c : Bool) (x y : ℤˣ) : |if c then (x : ℝ) - (y : ℝ) else (y : ℝ)| ≤ 2 := by
    split_ifs
    exacts [Int.abs_units_cast_sub_le_two x y, (Int.abs_units_cast_le_one y).trans one_le_two]
  exact (abs_mul_le_mul_of_abs_le (h L x y) (h S z w)).trans_eq (by norm_num)

/-- **A product of truncated flagged factors as a product of combinations of centered overlaps.**
This is the form of `f⁻` in Lemma 1.10.2; the two replicas of every overlap are distinct by
`flagged_pair_ne`. -/
theorem prod_fresh_overlap_eq_prod_sum {R J : Type*} (L S : J → Bool) (a b : J → R)
    (s : Finset J) (N : ℕ) (q : ℝ) (ρ : R ⊕ (J ⊕ J) → Fin N → ℤˣ) :
    ∏ j ∈ s, (skReplicaOverlapStat% N N q L S a b) j ρ =
      ∏ k : s, ∑ i : Bool × Bool, ((if L k then if i.1 then 1 else -1 else if i.1 then 1 else 0) *
          (if S k then if i.2 then 1 else -1 else if i.2 then 1 else 0)) * ((N + 1 : ℝ)⁻¹ *
        ((fun v : Fin N => (ρ (if L k && i.1 then .inl (a k) else .inr (.inl k.val)) v : ℝ)) ⬝ᵥ
          fun v : Fin N => (ρ (if S k && i.2 then .inl (b k) else .inr (.inr k.val)) v : ℝ)) - q) :=
  (prod_coe_sort s _).symm.trans (prod_congr rfl fun k _ =>
    (sum_centered_pairs_eq_fresh_overlap (fun (s : Fin N → ℤˣ) v => (s v : ℝ)) ρ (a k) (b k) k.val
      (L k) (S k) (N + 1 : ℝ)⁻¹ q).symm)

/-- **The coincidence coefficients of two flagged factors.** The leading factor `p` has the labels
`x, y` and is a pair (`T = true`) or a single (`T = false`) factor; the partner `u ≠ p` has the
flags `L, S` and the labels `a, b`. The signed sum of `b(c)` over the replica pairs of the two
factors is nonzero only for a partner of the same class with the same labels. It is then
`b(2) - 2 b(1) + b(0)` for pairs and `b(1) - b(0)` for singles. The hypothesis `hswap` excludes a
partner pair with the labels in the opposite order. -/
theorem flagged_coincidence_sum {R J : Type*} [DecidableEq R] [DecidableEq J] (f : ℕ → ℝ)
    {x y a b : R} {p u : J} (hpu : p ≠ u) (T L S : Bool)
    (hxy : T = true → x ≠ y) (hab : L = true → S = true → a ≠ b)
    (hswap : T = true → L = true → S = true → ¬(x = b ∧ y = a))
    (hLS : T = false → S = true → L = true) :
    (∑ m : Bool × Bool, ∑ i : Bool × Bool,
      ((if m.1 then 1 else -1) * (if T then if m.2 then 1 else -1 else if m.2 then 1 else 0)) *
        ((if L then if i.1 then 1 else -1 else if i.1 then 1 else 0) *
          (if S then if i.2 then 1 else -1 else if i.2 then 1 else 0)) *
        f (skCavityCoincidences (if m.1 then (.inl x : R ⊕ (J ⊕ J)) else .inr (.inl p))
          (if T && m.2 then .inl y else .inr (.inr p))
          (if L && i.1 then .inl a else .inr (.inl u))
          (if S && i.2 then .inl b else .inr (.inr u)))) =
      if L = true ∧ S = T ∧ a = x ∧ (T = true → b = y) then
        if T then f 2 - 2 * f 1 + f 0 else f 1 - f 0
      else 0 := by
  have hadd (P Q : Prop) [Decidable P] [Decidable Q] (h : ¬(P ∧ Q)) :
      f ((if P then 1 else 0) + if Q then 1 else 0) =
        f (if P then 1 else 0) + f (if Q then 1 else 0) - f 0 := by
    by_cases hP : P
    · simp [hP, show ¬Q from fun hQ => h ⟨hP, hQ⟩]
    · simp [hP]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, skCavityCoincidences_def, eq_comm (a := a),
    eq_comm (a := b)]
  cases T <;> cases L <;> cases S <;>
    simp only [↓reduceIte, Bool.false_eq_true, mul_one, Bool.and_true, reduceCtorEq, add_zero,
      Sum.inr.injEq, hpu, one_mul, mul_zero, Bool.and_self, zero_mul, Sum.inl.injEq, neg_mul,
      add_neg_cancel, IsEmpty.forall_iff, and_true, true_and, false_and, mul_neg, Bool.and_false,
      neg_zero, neg_neg, neg_add_cancel, zero_add, Bool.true_eq_false, and_false, forall_const,
      and_self]
  · exact absurd (hLS rfl rfl) Bool.false_ne_true
  · split_ifs <;> ring
  · rw [hadd _ _ fun h => hab rfl rfl (h.1.symm.trans h.2)]
    ring
  · rw [hadd _ _ fun h => hxy rfl (h.1.trans h.2.symm)]
    ring
  · rw [hadd _ _ fun h => hxy rfl (h.1.trans h.2.symm)]
    ring
  · by_cases h1 : x = a
    · have h2 : x ≠ b := fun h => hab rfl rfl (h1.symm.trans h)
      have h3 : y ≠ a := fun h => hxy rfl (h1.trans h.symm)
      by_cases h4 : y = b
      · simp only [ite_eq_left (And.intro h1 h4), ite_eq_left h1, ite_eq_right h2, ite_eq_right h3,
          ite_eq_left h4, zero_add, add_zero, one_add_one_eq_two]
        ring
      · simp only [ite_eq_right fun h : x = a ∧ y = b => h4 h.2, ite_eq_left h1, ite_eq_right h2,
          ite_eq_right h3, ite_eq_right h4, add_zero]
        ring
    · rw [ite_eq_right fun h : x = a ∧ y = b => h1 h.1]
      by_cases h2 : x = b
      · have h3 : y ≠ a := fun h => hswap rfl rfl rfl ⟨h2, h⟩
        have h4 : y ≠ b := fun h => hxy rfl (h2.trans h.symm)
        simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_right h4, zero_add,
          add_zero]
        ring
      · simp only [ite_eq_right h1, ite_eq_right h2, zero_add]
        rw [hadd _ _ fun h => hab rfl rfl (h.1.symm.trans h.2)]
        ring

/-- **Decoupled average of a product of two combinations of spin pairs.** The combination
`∑_m w_m (ε_{x m} ε_{y m} - q)` times `∑_i c_i ε_{a i} ε_{b i}` and a function `F` of the old
coordinates averages, at the decoupled endpoint, to `∑_{m, i} w_m c_i b(coinc)` times the average of
`F`, where `coinc` counts the coincidences of `{x m, y m}` with `{a i, b i}`. -/
theorem sk_cavity_decoupled_endpoint_pair_cov_lincomb (N : ℕ) (β q h : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (qhat : ℝ)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
    {R ι κ : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [Fintype κ] (w : ι → ℝ) {x y : ι → R}
    (hxy : ∀ m, x m ≠ y m) (c : κ → ℝ) {a b : κ → R} (hab : ∀ i, a i ≠ b i)
    (F : (R → Fin N → ℤˣ) → ℝ) :
    (∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : R → Fin (N + 1) → ℤˣ,
        F (fun r i => σ r i.castSucc) *
          ((∑ m, w m * ((σ (x m) (Fin.last N) : ℝ) * (σ (y m) (Fin.last N) : ℝ) - q)) *
            ∑ i, c i * ((σ (a i) (Fin.last N) : ℝ) * (σ (b i) (Fin.last N) : ℝ)))
        ∂(Measure.pi fun _ : R =>
          Measure.count.tilted (skCavityPathEnergy N β q h (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) =
    (∑ m, ∑ i, w m * c i *
        skCavityBUnscaled q qhat (skCavityCoincidences (x m) (y m) (a i) (b i))) *
      ∫ g', ∫ ρ : R → Fin N → ℤˣ, F ρ
        ∂(Measure.pi fun _ : R => Measure.count.tilted
          (fun r : Fin N → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
            h * ∑ i : Fin N, (r i : ℝ)))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  have hpt (σ : R → Fin (N + 1) → ℤˣ) : F (fun r i => σ r i.castSucc) *
      ((∑ m, w m * ((σ (x m) (Fin.last N) : ℝ) * (σ (y m) (Fin.last N) : ℝ) - q)) *
        ∑ i, c i * ((σ (a i) (Fin.last N) : ℝ) * (σ (b i) (Fin.last N) : ℝ))) =
      ∑ i, c i * (F (fun r i => σ r i.castSucc) *
        ((∑ m, w m * ((σ (x m) (Fin.last N) : ℝ) * (σ (y m) (Fin.last N) : ℝ) - q)) *
          ((σ (a i) (Fin.last N) : ℝ) * (σ (b i) (Fin.last N) : ℝ)))) := by
    simp only [mul_sum (s := (univ : Finset κ)), mul_left_comm (c _)]
  simp_rw [hpt]
  rw [integral_nested_gibbs_finset_sum _ _ _ (measurable_skCavityPathEnergy N β q h (π / 2)),
    sum_comm, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sk_cavity_decoupled_endpoint_pair_cov_combo N β q h hfix qhat hqhat w hxy (hab i) F,
    ← mul_assoc, mul_sum]
  exact congrArg (· * _) (sum_congr rfl fun m _ => by ring)

end SpinGlasses
