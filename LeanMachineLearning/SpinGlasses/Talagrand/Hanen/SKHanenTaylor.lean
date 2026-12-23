/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIterBound
public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPathVanishing
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.TaylorCoefficient

/-!
# Taylor bound for spin-difference observables (Talagrand, Corollaries 1.11.6, 1.11.7)

If `V` has `s` pairs, `|V* ∩ J| ≤ r`, then the first `a - 1` derivatives of `u ↦ ν_u(η_V ε_J f̂ f⁻)`
vanish at `u = 0` (Lemma 1.11.5), where `a = ⌈(s - r)/2⌉`, so Taylor's formula with Lagrange
remainder and Lemma 1.11.3 bound the coupled value `ν_1 = ν`:
`|ν(η_V ε_J f̂ f⁻)| ≤ K (N+1)^{-a/2} ν((f̂ f⁻)²)^{1/2}`.

## Main declarations

* `SpinGlasses.skCavityPathMean_one`: `ν_1` is the `(N+1)`-spin SK average.
* `SpinGlasses.abs_sk_eta_taylor_le`: Corollary 1.11.6.
* `SpinGlasses.sk_eta_overlap_shifted_bound`: Corollary 1.11.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- At `u = 1` the cavity path is the coupled `(N+1)`-spin SK system. -/
theorem skCavityPathMean_one (N n : ℕ) (β q h : ℝ) (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    skCavityPathMean N n β q h 1 f =
      ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            h * ∑ i : Fin (N + 1), (a i : ℝ))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
  have := integral_sk_cavity_path_zero N n β q h f
  simp only [skCavityPathMean] at this ⊢
  rw [Real.sqrt_one, Real.arccos_one]
  exact this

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
    rw [Real.sqrt_div hC, Real.sqrt_pow_eq_rpow_div_two ht.le k]
  have hder (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      |iteratedDerivWithin (m + 1) (fun u => skCavityPathMean N n β q h u f)
          (Set.Icc 0 1) u| ≤ D * Real.sqrt C / t ^ (((m : ℝ) + k + 1) / 2) := by
    have hb := hDb β h q hx N f u hu
    rw [← skCavityPathMean_one N n β q h] at hb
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
      |∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ,
          F (fun k i => σ k i.castSucc) *
            (∏ w : Fin s, (((σ (pairMap w).1 (Fin.last N) : ℤˣ) : ℝ) -
              ((σ (pairMap w).2 (Fin.last N) : ℤˣ) : ℝ))) *
            (∏ j ∈ J, ((σ j (Fin.last N) : ℤˣ) : ℝ)) * fhat (fun k => σ k (Fin.last N))
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
              h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)| ≤
      K / ((N : ℝ) + 1) ^ (((((s - r + 1) / 2 : ℕ) : ℕ) : ℝ) / 2) *
        Real.sqrt (∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ,
            (F (fun k i => σ k i.castSucc) * fhat (fun k => σ k (Fin.last N))) ^ 2
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
              h * ∑ i : Fin (N + 1), (a i : ℝ))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) := by
  obtain ⟨K0, hK0, hK0'⟩ := abs_iteratedDerivWithin_skCavityPathMean_le hΘ ((s - r + 1) / 2) n
  refine ⟨K0 * 2 ^ s + 1, by positivity, ?_⟩
  intro β h q hx N pairMap hdisj J hcard F fhat hfhat
  have hq := fixedPoint_mem_Icc (hΘ.fixedPoint hx)
  set a : ℕ := (s - r + 1) / 2 with ha
  set G : (Fin n → Fin (N + 1) → ℤˣ) → ℝ := fun σ => F (fun k i => σ k i.castSucc) *
    (∏ w : Fin s, (((σ (pairMap w).1 (Fin.last N) : ℤˣ) : ℝ) -
      ((σ (pairMap w).2 (Fin.last N) : ℤˣ) : ℝ))) *
    (∏ j ∈ J, ((σ j (Fin.last N) : ℤˣ) : ℝ)) * fhat (fun k => σ k (Fin.last N)) with hG
  set S : ℝ := ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ,
      (F (fun k i => σ k i.castSucc) * fhat (fun k => σ k (Fin.last N))) ^ 2
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) with hS
  -- the size of the spin-difference product
  have hgsq : ∀ σ, G σ ^ 2 ≤ (4 : ℝ) ^ s *
      (F (fun k i => σ k i.castSucc) * fhat (fun k => σ k (Fin.last N))) ^ 2 := fun σ => by
    have hd := prod_units_sub_sq_le (fun k => σ k (Fin.last N)) (fun w => (pairMap w).1)
      (fun w => (pairMap w).2) (Finset.univ : Finset (Fin s))
    rw [Finset.prod_pow, Finset.card_univ, Fintype.card_fin] at hd
    have hJ : (∏ j ∈ J, ((σ j (Fin.last N) : ℤˣ) : ℝ)) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun j _ => Int.units_cast_sq _
    refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
    simp only [hG, mul_pow, hJ]
    ring
  have hνg : (∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, G σ ^ 2
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) ≤ 4 ^ s * S := by
    calc _ ≤ ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, (4 : ℝ) ^ s *
          (F (fun k i => σ k i.castSucc) * fhat (fun k => σ k (Fin.last N))) ^ 2
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
              h * ∑ i : Fin (N + 1), (a i : ℝ))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) :=
          integral_integral_sk_replica_mono N n β h hgsq
      _ = 4 ^ s * S := by simp only [integral_const_mul, hS]
  have hsqrt : ∀ x : ℝ, x ≤ 4 ^ s * S → Real.sqrt x ≤ 2 ^ s * Real.sqrt S := fun x hx => by
    refine (Real.sqrt_le_sqrt hx).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), show (4 : ℝ) ^ s = (2 ^ s) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
  set f₁ : ℝ → ℝ := fun t => skCavityPathMean N n β q h t G with hf₁
  have hbound : ∀ u ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin a f₁ (Set.Icc 0 1) u| ≤
      K0 / ((N : ℝ) + 1) ^ ((a : ℝ) / 2) * (2 ^ s * Real.sqrt S) := fun u hu =>
    (hK0' β h q hx N G u hu).trans
      (mul_le_mul_of_nonneg_left (hsqrt _ hνg) (by positivity))
  have hvan : ∀ k, 2 * k + r < s → iteratedDerivWithin k f₁ (Set.Icc 0 1) 0 = 0 := fun k hk =>
    iteratedDerivWithin_skCavityPathMean_zero_vanishing N k n β q h hq
      (Finset.univ : Finset (Fin s)) pairMap (fun u _ v _ huv => hdisj u v huv) J hcard
      (by simpa using hk) F fhat (fun ε i t hi => hfhat ε i t hi)
  have key : |f₁ 1| ≤ K0 / ((N : ℝ) + 1) ^ ((a : ℝ) / 2) * (2 ^ s * Real.sqrt S) :=
    norm_apply_one_le_of_iteratedDerivWithin_eq_zero
      (contDiffOn_skCavityPathMean N n β q h hq G a) (fun k hk => hvan k (by omega)) hbound
  rw [← skCavityPathMean_one N n β q h]
  calc _ ≤ _ := key
    _ = (K0 * 2 ^ s) / ((N : ℝ) + 1) ^ ((a : ℝ) / 2) * Real.sqrt S := by ring
    _ ≤ _ := by gcongr; linarith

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
      |∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ,
          (∏ w : Fin s, (((σ (pairMap w).1 (Fin.last N) : ℤˣ) : ℝ) -
            ((σ (pairMap w).2 (Fin.last N) : ℤˣ) : ℝ))) *
          (∏ j ∈ J, (σ j (Fin.last N) : ℝ)) *
          ∏ j : Fin m, (((N + 1 : ℝ)⁻¹ *
            (fun i : Fin N => (σ (x j) i.castSucc : ℝ)) ⬝ᵥ
              (fun i : Fin N => (σ (y j) i.castSucc : ℝ))) - q')
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
              h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)| ≤
      K / ((N : ℝ) + 1) ^ (((((s - r + 1) / 2 + m : ℕ) : ℝ)) / 2) := by
  obtain ⟨K1, hK1pos, hK1⟩ := abs_sk_eta_taylor_le hΘ n s r
  obtain ⟨K2, hK2pos, hK2⟩ := sk_cavity_prod_sq_shift_le
    hΘ m 1 |L| (abs_nonneg L)
  refine ⟨K1 * (Real.sqrt K2 + 1), by positivity, ?_⟩
  intro β h q q' hx N pairMap hdisj J hcard x y hxy hshift
  have hT := hK1 β h q hx N pairMap hdisj J hcard
    (fun ρ => ∏ j : Fin m, (((N + 1 : ℝ)⁻¹ *
      (fun i : Fin N => (ρ (x j) i : ℝ)) ⬝ᵥ (fun i : Fin N => (ρ (y j) i : ℝ))) - q'))
    (fun _ => 1) (by intros; rfl)
  simp only [mul_one] at hT
  have hM : (∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ,
      (∏ j : Fin m, (((N + 1 : ℝ)⁻¹ *
        (fun i : Fin N => (σ (x j) i.castSucc : ℝ)) ⬝ᵥ
          (fun i : Fin N => (σ (y j) i.castSucc : ℝ))) - q')) ^ 2
      ∂(Measure.pi fun _ : Fin n => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
        (Real.sqrt (N + 1))⁻¹ * β *
          (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (a i : ℝ))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) ≤ K2 / ((N : ℝ) + 1) ^ m := by
    have hW : ∀ (σ : Fin n → Fin (N + 1) → ℤˣ), |(1 : ℝ)| ≤ 1 := by simp
    have hkey := hK2 β h q q' hx N n x y hxy
      (hshift.trans (div_le_div_of_nonneg_right (le_abs_self L) (by positivity))) (fun _ => 1) hW
    simpa using hkey
  have hN1 : 0 ≤ (N : ℝ) + 1 := by positivity
  have hsqrtM : Real.sqrt (∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ,
      (∏ j : Fin m, (((N + 1 : ℝ)⁻¹ *
        (fun i : Fin N => (σ (x j) i.castSucc : ℝ)) ⬝ᵥ
          (fun i : Fin N => (σ (y j) i.castSucc : ℝ))) - q')) ^ 2
      ∂(Measure.pi fun _ : Fin n => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
        (Real.sqrt (N + 1))⁻¹ * β *
          (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (a i : ℝ))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) ≤
      Real.sqrt K2 / ((N : ℝ) + 1) ^ ((m : ℝ) / 2) := by
    refine (Real.sqrt_le_sqrt hM).trans_eq ?_
    rw [Real.sqrt_div (by positivity), Real.sqrt_pow_eq_rpow_div_two hN1]
  have hcomm : (fun σ : Fin n → Fin (N + 1) → ℤˣ =>
      (∏ j : Fin m, (((N + 1 : ℝ)⁻¹ *
        (fun i : Fin N => (σ (x j) i.castSucc : ℝ)) ⬝ᵥ
          (fun i : Fin N => (σ (y j) i.castSucc : ℝ))) - q')) *
      (∏ w : Fin s, (((σ (pairMap w).1 (Fin.last N) : ℤˣ) : ℝ) -
        ((σ (pairMap w).2 (Fin.last N) : ℤˣ) : ℝ))) *
      (∏ j ∈ J, (σ j (Fin.last N) : ℝ))) =
      fun σ => (∏ w : Fin s, (((σ (pairMap w).1 (Fin.last N) : ℤˣ) : ℝ) -
        ((σ (pairMap w).2 (Fin.last N) : ℤˣ) : ℝ))) *
      (∏ j ∈ J, (σ j (Fin.last N) : ℝ)) *
      ∏ j : Fin m, (((N + 1 : ℝ)⁻¹ *
        (fun i : Fin N => (σ (x j) i.castSucc : ℝ)) ⬝ᵥ
          (fun i : Fin N => (σ (y j) i.castSucc : ℝ))) - q') := by
    funext σ
    ring
  rw [hcomm] at hT
  refine hT.trans ?_
  have hdiv : K1 / ((N : ℝ) + 1) ^ ((((s - r + 1) / 2 : ℕ) : ℝ) / 2) *
      (Real.sqrt K2 / ((N : ℝ) + 1) ^ ((m : ℝ) / 2)) =
      (K1 * Real.sqrt K2) / ((N : ℝ) + 1) ^ (((((s - r + 1) / 2 + m : ℕ) : ℝ)) / 2) := by
    rw [Real.div_rpow_mul_div_rpow (by positivity)]
    push_cast
    ring_nf
  calc _ ≤ K1 / ((N : ℝ) + 1) ^ ((((s - r + 1) / 2 : ℕ) : ℝ) / 2) *
          (Real.sqrt K2 / ((N : ℝ) + 1) ^ ((m : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hsqrtM (by positivity)
    _ = (K1 * Real.sqrt K2) / ((N : ℝ) + 1) ^ (((((s - r + 1) / 2 + m : ℕ) : ℝ)) / 2) := hdiv
    _ ≤ K1 * (Real.sqrt K2 + 1) / ((N : ℝ) + 1) ^ (((((s - r + 1) / 2 + m : ℕ) : ℝ)) / 2) := by
      gcongr
      linarith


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
      |∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ,
          (∏ w : Fin (2 * p), (((σ (pairMap w).1 (Fin.last N) : ℤˣ) : ℝ) -
            ((σ (pairMap w).2 (Fin.last N) : ℤˣ) : ℝ))) *
          ∏ j : Fin m, (((N + 1 : ℝ)⁻¹ *
            (fun i : Fin N => (σ (x j) i.castSucc : ℝ)) ⬝ᵥ
              (fun i : Fin N => (σ (y j) i.castSucc : ℝ))) - q')
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
              h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)| ≤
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
      |∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ,
          (∏ w : Fin (2 * p), (((σ (pairMap w).1 (Fin.last N) : ℤˣ) : ℝ) -
            ((σ (pairMap w).2 (Fin.last N) : ℤˣ) : ℝ))) *
          ∏ j : Fin m, (((N + 1 : ℝ)⁻¹ *
            (fun i : Fin N => (σ (x j) i.castSucc : ℝ)) ⬝ᵥ
              (fun i : Fin N => (σ (y j) i.castSucc : ℝ))) - q)
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
              h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)| ≤
      K / ((N : ℝ) + 1) ^ ((((p + m : ℕ) : ℝ)) / 2) := by
  obtain ⟨K, hK, hbound⟩ := sk_eta_overlap_arbitrary_shift_bound hΘ n p m 0
  refine ⟨K, hK, ?_⟩
  intro β h q hx N pairMap hdisj x y hxy
  exact hbound β h q q hx N pairMap hdisj x y hxy (by simp)

end SpinGlasses
