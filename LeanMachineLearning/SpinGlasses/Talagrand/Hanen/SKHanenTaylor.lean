/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRpow
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIterBound
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPathVanishing
import LeanMachineLearning.ForMathlib.Analysis.Calculus.TaylorCoefficient
public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIteratedDeriv
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPathCalculus
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.HigherOrderCavity.SKCavityHigherOrder
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# Taylor bound for spin-difference observables (Talagrand, Corollaries 1.11.6, 1.11.7)

If `V` has `s` pairs, `|V* ∩ J| ≤ r`, then the first `a - 1` derivatives of `u ↦ ν_u(η_V ε_J f̂ f⁻)`
vanish at `u = 0` (Lemma 1.11.5), where `a = ⌈(s - r)/2⌉`, so Taylor's formula with Lagrange
remainder and Lemma 1.11.3 bound the coupled value `ν_1 = ν`:
`|ν(η_V ε_J f̂ f⁻)| ≤ K (N+1)^{-a/2} ν((f̂ f⁻)²)^{1/2}`.

## Main declarations

* `SpinGlasses.abs_sk_eta_taylor_le`: Corollary 1.11.6.
* `SpinGlasses.sk_eta_overlap_shifted_bound`: Corollary 1.11.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- Retain a cavity Taylor coefficient using vanishing lower derivatives and a square-moment
bound. The moment degree `k` is independent of the derivative order `m`; in particular `m = 0`
compares the coupled and decoupled means. No special form of the observable is required. -/
theorem skCavityPathMean_taylor_coefficient_le {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ)
    (m k n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ →
      ∀ (N : ℕ) (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ)
      (C : ℝ), 0 ≤ C →
      skCavityPathMean N n β q h 1 (fun σ => f σ ^ 2) ≤ C / ((N : ℝ) + 1) ^ k →
      (∀ j < m, iteratedDerivWithin j (fun u => skCavityPathMean N n β q h u f)
        (Set.Icc 0 1) 0 = 0) →
      |skCavityPathMean N n β q h 1 f - (m.factorial : ℝ)⁻¹ *
        iteratedDerivWithin m (fun u => skCavityPathMean N n β q h u f)
          (Set.Icc 0 1) 0| ≤
        D * Real.sqrt C / ((N : ℝ) + 1) ^ (((m : ℝ) + k + 1) / 2) := by
  obtain ⟨D, hD, hDb⟩ := abs_iteratedDerivWithin_skCavityPathMean_le hΘ (m + 1) n
  refine ⟨D, hD, ?_⟩
  intro β h q hx N f C hC hmoment hzero
  let t : ℝ := (N : ℝ) + 1
  have ht : 0 < t := by dsimp [t]; positivity
  have hL2 : Real.sqrt (skCavityPathMean N n β q h 1 (fun σ => f σ ^ 2)) ≤
      Real.sqrt C / t ^ ((k : ℝ) / 2) := by
    refine (Real.sqrt_le_sqrt hmoment).trans_eq ?_
    rw [Real.sqrt_div hC, Real.sqrt_pow_eq_rpow ht.le k]
  have hder (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      |iteratedDerivWithin (m + 1) (fun u => skCavityPathMean N n β q h u f)
          (Set.Icc 0 1) u| ≤ D * Real.sqrt C / t ^ (((m : ℝ) + k + 1) / 2) := by
    have hb := hDb β h q hx N f u hu
    calc
      _ ≤ D / t ^ (((m + 1 : ℕ) : ℝ) / 2) *
          (Real.sqrt C / t ^ ((k : ℝ) / 2)) :=
        hb.trans (mul_le_mul_of_nonneg_left hL2 (by positivity))
      _ = _ := by
        rw [Real.div_rpow_mul_div_rpow ht]
        congr 2
        push_cast
        ring
  have hc := contDiffOn_skCavityPathMean N n β q h (fixedPoint_mem_Icc (hΘ.fixedPoint hx)) f (m + 1)
  have hb := norm_sub_taylor_coefficient_le (s := m) (a := m) le_rfl hc (fun _ => 0)
    (M := D * Real.sqrt C / t ^ (((m : ℝ) + k + 1) / 2))
    (fun j hj hne => by
      have hjm : j < m := by have := mem_range.mp hj; omega
      rw [hzero j hjm, smul_zero, norm_zero])
    (fun u hu => by simpa only [Real.norm_eq_abs] using hder u hu)
  simpa only [sum_const_zero, zero_add, smul_eq_mul, Real.norm_eq_abs] using hb

/-- The square of `x η_V ε_J y` is at most `4 ^ |V| (x y) ^ 2`, because `ε_J ^ 2 = 1` and
`|η_w| ≤ 2`. -/
private theorem sq_mul_prod_units_sub_mul_prod_units_mul_le {n s : ℕ}
    (pairMap : Fin s → Fin n × Fin n) (J : Finset (Fin n)) (ε : Fin n → ℤˣ) (x y : ℝ) :
    (x * (∏ w, ((ε (pairMap w).1 : ℝ) - (ε (pairMap w).2 : ℝ))) * (∏ j ∈ J, (ε j : ℝ)) * y) ^ 2 ≤
      4 ^ s * (x * y) ^ 2 := by
  have hd := Int.prod_units_cast_sub_sq_le_four_pow (R := ℝ) (Finset.univ : Finset (Fin s))
    (fun w => ε (pairMap w).1) fun w => ε (pairMap w).2
  rw [Finset.prod_pow, Finset.card_univ, Fintype.card_fin] at hd
  have hJ : (∏ j ∈ J, (ε j : ℝ)) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun j _ => Int.units_cast_sq _
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
  simp only [mul_pow, hJ]
  ring

/-- **Talagrand's Corollary 1.11.6 (Eq. (1.335)).**  Let `s` replica pairs `pairMap w` be pairwise
disjoint, `J` a set of replicas with `|V* ∩ J| ≤ r`, `F` a function of the old spins and `f̂` a
function of the last spins not depending on `V*`.  With `a = ⌈(s - r)/2⌉ = (s - r + 1)/2`
(natural division), the `(N+1)`-spin SK average of `F η_V ε_J f̂` is at most
`K (N+1)^{-a/2} ν((F f̂)²)^{1/2}`, with `K = K(s, n, r, Θ)` chosen before everything else. -/
theorem abs_sk_eta_taylor_le {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (n s r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ →
      ∀ (N : ℕ) (pairMap : Fin s → Fin n × Fin n),
      (∀ u v : Fin s, u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      ∀ (J : Finset (Fin n)),
      ((Finset.univ : Finset (Fin s)).biUnion
        (fun v => {(pairMap v).1, (pairMap v).2}) ∩ J).card ≤ r →
      ∀ (F : (Fin n → Fin N → ℤˣ) → ℝ) (fhat : (Fin n → ℤˣ) → ℝ),
      (∀ (ε : Fin n → ℤˣ) (i : Fin n) (t : ℤˣ),
        i ∈ (Finset.univ : Finset (Fin s)).biUnion (fun v => {(pairMap v).1, (pairMap v).2}) →
        fhat (Function.update ε i t) = fhat ε) →
      |skCavityPathMean N n β q h 1 (fun σ =>
          F (fun k i => σ k i.castSucc) *
            (∏ w : Fin s, (((σ (pairMap w).1 (Fin.last N) : ℤˣ) : ℝ) -
              ((σ (pairMap w).2 (Fin.last N) : ℤˣ) : ℝ))) *
            (∏ j ∈ J, ((σ j (Fin.last N) : ℤˣ) : ℝ)) * fhat (fun k => σ k (Fin.last N)))| ≤
      K / ((N : ℝ) + 1) ^ (((((s - r + 1) / 2 : ℕ) : ℕ) : ℝ) / 2) *
        √(skCavityPathMean N n β q h 1 (fun σ =>
            (F (fun k i => σ k i.castSucc) * fhat (fun k => σ k (Fin.last N))) ^ 2)) := by
  obtain ⟨K0, hK0, hK0'⟩ := abs_iteratedDerivWithin_skCavityPathMean_le hΘ ((s - r + 1) / 2) n
  refine ⟨K0 * 2 ^ s, by positivity, ?_⟩
  intro β h q hx N pairMap hdisj J hcard F fhat hfhat
  have hq := fixedPoint_mem_Icc (hΘ.fixedPoint hx)
  set a : ℕ := (s - r + 1) / 2 with ha
  set G : (Fin n → Fin (N + 1) → ℤˣ) → ℝ := fun σ => F (fun k i => σ k i.castSucc) *
    (∏ w : Fin s, (((σ (pairMap w).1 (Fin.last N) : ℤˣ) : ℝ) -
      ((σ (pairMap w).2 (Fin.last N) : ℤˣ) : ℝ))) *
    (∏ j ∈ J, ((σ j (Fin.last N) : ℤˣ) : ℝ)) * fhat (fun k => σ k (Fin.last N))
  set S : ℝ := skCavityPathMean N n β q h 1 (fun σ =>
    (F (fun k i => σ k i.castSucc) * fhat (fun k => σ k (Fin.last N))) ^ 2)
  -- the size of the spin-difference product
  have hG : √(skCavityPathMean N n β q h 1 (fun σ => G σ ^ 2)) ≤ 2 ^ s * √S := by
    calc _ ≤ √(4 ^ s * S) := Real.sqrt_le_sqrt ((skCavityPathMean_mono N n β q h 1 fun σ =>
          sq_mul_prod_units_sub_mul_prod_units_mul_le pairMap J (fun k => σ k (Fin.last N)) _
            _).trans_eq (skCavityPathMean_const_mul N n β q h 1 _ _))
      _ = 2 ^ s * √S := by
          rw [Real.sqrt_mul (by positivity), show (4 : ℝ) ^ s = (2 ^ s) ^ 2 by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
  have hvan (k : ℕ) (hk : k < a) : iteratedDerivWithin k (fun t => skCavityPathMean N n β q h t G)
      (Set.Icc 0 1) 0 = 0 :=
    iteratedDerivWithin_skCavityPathMean_zero_vanishing N k n β q h hq
      (Finset.univ : Finset (Fin s)) pairMap (fun u _ v _ huv => hdisj u v huv) J hcard
      (by rw [Finset.card_univ, Fintype.card_fin]; omega) F fhat hfhat
  have key : |skCavityPathMean N n β q h 1 G| ≤
      K0 / ((N : ℝ) + 1) ^ ((a : ℝ) / 2) * (2 ^ s * √S) :=
    norm_apply_one_le_of_iteratedDerivWithin_eq_zero
      (contDiffOn_skCavityPathMean N n β q h hq G a) hvan fun u hu =>
        (hK0' β h q hx N G u hu).trans (mul_le_mul_of_nonneg_left hG (by positivity))
  exact key.trans_eq (by ring)

/-- A product of truncated overlaps with shifted centering, spin differences of either
parity, and an additional spin monomial controlled by `r` touched replicas. -/
theorem sk_eta_trunc_overlap_spin_bound {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ)
    (n s r m : ℕ) (L : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q q' : ℝ), (β, h, q) ∈ Θ →
      ∀ (N : ℕ) (pairMap : Fin s → Fin n × Fin n),
      (∀ u v : Fin s, u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      ∀ (J : Finset (Fin n)),
      ((Finset.univ : Finset (Fin s)).biUnion
        (fun v => {(pairMap v).1, (pairMap v).2}) ∩ J).card ≤ r →
      ∀ (x y : Fin m → Fin n), (∀ j, x j ≠ y j) →
      |q - q'| ≤ L / ((N : ℝ) + 1) →
      |skCavityPathMean N n β q h 1 (fun σ =>
          (∏ w : Fin s, (((σ (pairMap w).1 (Fin.last N) : ℤˣ) : ℝ) -
            ((σ (pairMap w).2 (Fin.last N) : ℤˣ) : ℝ))) *
          (∏ j ∈ J, (σ j (Fin.last N) : ℝ)) *
          ∏ j : Fin m, (((N + 1 : ℝ)⁻¹ *
            (fun i : Fin N => (σ (x j) i.castSucc : ℝ)) ⬝ᵥ
              (fun i : Fin N => (σ (y j) i.castSucc : ℝ))) - q'))| ≤
      K / ((N : ℝ) + 1) ^ (((((s - r + 1) / 2 + m : ℕ) : ℝ)) / 2) := by
  obtain ⟨K1, hK1, hK1b⟩ := abs_sk_eta_taylor_le hΘ n s r
  obtain ⟨K2, hK2, hK2b⟩ := sk_cavity_prod_sq_shift_le hΘ m 1 |L| (abs_nonneg L)
  refine ⟨K1 * √K2, by positivity, ?_⟩
  intro β h q q' hx N pairMap hdisj J hcard x y hxy hshift
  have hN : 0 < (N : ℝ) + 1 := by positivity
  have hT := hK1b β h q hx N pairMap hdisj J hcard
    (fun ρ => ∏ j : Fin m, (((N + 1 : ℝ)⁻¹ *
      (fun i : Fin N => (ρ (x j) i : ℝ)) ⬝ᵥ (fun i : Fin N => (ρ (y j) i : ℝ))) - q'))
    (fun _ => 1) (by intros; rfl)
  have hM : √(skCavityPathMean N n β q h 1 (fun σ => ((∏ j : Fin m, (((N + 1 : ℝ)⁻¹ *
      (fun i : Fin N => (σ (x j) i.castSucc : ℝ)) ⬝ᵥ
        (fun i : Fin N => (σ (y j) i.castSucc : ℝ))) - q')) * 1) ^ 2)) ≤
      √K2 / ((N : ℝ) + 1) ^ ((m : ℝ) / 2) := by
    rw [← Real.sqrt_pow_eq_rpow hN.le, ← Real.sqrt_div hK2.le, skCavityPathMean_one]
    refine Real.sqrt_le_sqrt ?_
    simpa only [one_mul, mul_one] using hK2b β h q q' hx N n x y hxy
      (hshift.trans (div_le_div_of_nonneg_right (le_abs_self L) hN.le)) (fun _ => 1)
      fun _ => abs_one.le
  refine (le_of_eq (congrArg (fun f => |skCavityPathMean N n β q h 1 f|)
    (funext fun σ => ?_))).trans (hT.trans ((mul_le_mul_of_nonneg_left hM
      (by positivity)).trans_eq ?_))
  · ring
  · rw [Real.div_rpow_mul_div_rpow hN]
    push_cast
    ring_nf

/-- Corollary 1.11.7 with centering `q'` at distance at most `L / (N+1)` from
the fixed point `q`. The constant is uniform in the system size and in the shift. -/
theorem sk_eta_overlap_arbitrary_shift_bound {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ)
    (n p m : ℕ) (L : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q q' : ℝ), (β, h, q) ∈ Θ →
      ∀ (N : ℕ) (pairMap : Fin (2 * p) → Fin n × Fin n),
      (∀ u v : Fin (2 * p), u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      ∀ (x y : Fin m → Fin n), (∀ j, x j ≠ y j) →
      |q - q'| ≤ L / ((N : ℝ) + 1) →
      |skCavityPathMean N n β q h 1 (fun σ =>
          (∏ w : Fin (2 * p), (((σ (pairMap w).1 (Fin.last N) : ℤˣ) : ℝ) -
            ((σ (pairMap w).2 (Fin.last N) : ℤˣ) : ℝ))) *
          ∏ j : Fin m, (((N + 1 : ℝ)⁻¹ *
            (fun i : Fin N => (σ (x j) i.castSucc : ℝ)) ⬝ᵥ
              (fun i : Fin N => (σ (y j) i.castSucc : ℝ))) - q'))| ≤
      K / ((N : ℝ) + 1) ^ ((((p + m : ℕ) : ℝ)) / 2) := by
  obtain ⟨K, hK, hbound⟩ := sk_eta_trunc_overlap_spin_bound hΘ n (2 * p) 0 m L
  refine ⟨K, hK, ?_⟩
  intro β h q q' hx N pairMap hdisj x y hxy hshift
  have hp : (2 * p - 0 + 1) / 2 = p := by omega
  have key := hbound β h q q' hx N pairMap hdisj ∅ (by simp) x y hxy hshift
  simpa only [Finset.prod_empty, mul_one, hp] using key


/-- **Talagrand's Corollary 1.11.7 (Eq. (1.336)).** Pairing bound for shifted overlaps:
for `s = 2p` spin differences and `m` truncated centered overlaps, the expectation is
bounded by `K / (N + 1)^{(p + m)/2}`, uniformly on a uniformly replica
symmetric set. -/
theorem sk_eta_overlap_shifted_bound {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (n p m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ →
      ∀ (N : ℕ) (pairMap : Fin (2 * p) → Fin n × Fin n),
      (∀ u v : Fin (2 * p), u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      ∀ (x y : Fin m → Fin n), (∀ j, x j ≠ y j) →
      |skCavityPathMean N n β q h 1 (fun σ =>
          (∏ w : Fin (2 * p), (((σ (pairMap w).1 (Fin.last N) : ℤˣ) : ℝ) -
            ((σ (pairMap w).2 (Fin.last N) : ℤˣ) : ℝ))) *
          ∏ j : Fin m, (((N + 1 : ℝ)⁻¹ *
            (fun i : Fin N => (σ (x j) i.castSucc : ℝ)) ⬝ᵥ
              (fun i : Fin N => (σ (y j) i.castSucc : ℝ))) - q))| ≤
      K / ((N : ℝ) + 1) ^ ((((p + m : ℕ) : ℝ)) / 2) := by
  obtain ⟨K, hK, hbound⟩ := sk_eta_overlap_arbitrary_shift_bound hΘ n p m 0
  refine ⟨K, hK, ?_⟩
  intro β h q hx N pairMap hdisj x y hxy
  exact hbound β h q q hx N pairMap hdisj x y hxy (by simp)

end SpinGlasses
