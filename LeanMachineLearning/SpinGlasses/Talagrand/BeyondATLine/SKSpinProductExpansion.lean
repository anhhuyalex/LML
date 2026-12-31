/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATRows
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCavityTaylor
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCovarianceRows
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.ReplicaAverage
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.SiteSymmetry

/-!
# The mean of a product of spins of one site

Let `ε_r` be the last spin of the replica `r` in the SK model. The mean of `ε_1 ⋯ ε_n` is close to
`𝔼 tanh^n (β √q Z + h)`, where `q` solves the fixed point equation. The error is at most a multiple
of `𝔼 ⟨(R₁₂ - q)²⟩ + 1 / N`, if the coefficient `1 - β² (1 - 4q + 3 𝔼 tanh⁴)` is not zero. In
Talagrand's Section 1.8 the corresponding results use `4 β² < 1`. The proof is the second order
expansion along the cavity path, whose first order term is a multiple of the mean of `R₁₂ - q`. For
two replicas this gives an equation for that mean.

## Main results

* `SpinGlasses.abs_sk_avg_prod_last_spin_sub_le`: the first order expansion for `n` replicas.
* `SpinGlasses.exists_forall_abs_sk_avg_prod_last_spin_sub_le`: the bound for the error, with a
  constant that depends only on `n` and on bounds for the parameters.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Sections 1.8 and 1.9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **The product of the spins of `n` replicas with the spins of a pair of replicas** is a product
of spins again, because the square of a spin is one. The number of factors is `n - 2`, `n` or
`n + 2` for the three families of pairs of Eq. (1.152). -/
private theorem exists_finset_prod_mul_pair_eq (n : ℕ) (j : SKCavityReplicaPair n) :
    ∃ S : Finset (Option (Option (Fin n))),
      S.card = (match j with
        | Sum.inl _ => n - 2
        | Sum.inr (Sum.inl _) => n
        | Sum.inr (Sum.inr _) => n + 2) ∧
      ∀ v : Option (Option (Fin n)) → ℝ, (∀ a, v a * v a = 1) →
        (∏ r : Fin n, v (some (some r))) *
          (v (skCavityReplicaPairMap j).1 * v (skCavityReplicaPairMap j).2) = ∏ a ∈ S, v a := by
  let so : Fin n ↪ Option (Option (Fin n)) :=
    Function.Embedding.some.trans Function.Embedding.some
  have hso (r : Fin n) : so r = some (some r) := rfl
  have hv1 (v : Option (Option (Fin n)) → ℝ) (hv : ∀ a, v a * v a = 1) (T : Finset (Fin n))
      {i : Fin n} (hi : i ∈ T) :
      (∏ r ∈ T, v (some (some r))) * v (some (some i)) = ∏ r ∈ T.erase i, v (some (some r)) := by
    rw [← Finset.prod_erase_mul _ _ hi, mul_assoc, hv, mul_one]
  rcases j with s | s | s
  · have hne : s.val.2 ∈ Finset.univ.erase s.val.1 := by simp [s.property.ne']
    refine ⟨((Finset.univ.erase s.val.1).erase s.val.2).map so, ?_, fun v hv => ?_⟩
    · simp only [Finset.card_map, Finset.card_erase_of_mem hne,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    · rw [Finset.prod_map, ← mul_assoc]
      exact (congrArg (· * _) (hv1 v hv _ (Finset.mem_univ _))).trans (hv1 v hv _ hne)
  · have hn : some none ∉ (Finset.univ.erase s).map so := by simp [hso]
    refine ⟨Finset.cons (some none) ((Finset.univ.erase s).map so) hn, ?_, fun v hv => ?_⟩
    · simp only [Finset.card_cons, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      have := s.pos
      omega
    · rw [Finset.prod_cons, Finset.prod_map, ← mul_assoc, mul_comm (v _)]
      exact congrArg (· * _) (hv1 v hv _ (Finset.mem_univ _))
  · have hn : some none ∉ Finset.univ.map so := by simp [hso]
    have hn' : none ∉ Finset.cons (some none) (Finset.univ.map so) hn := by simp [hso]
    refine ⟨Finset.cons none (Finset.cons (some none) (Finset.univ.map so) hn) hn', ?_,
      fun v _ => ?_⟩
    · simp only [Finset.card_cons, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.prod_cons, Finset.prod_cons, Finset.prod_map]
      simp only [skCavityReplicaPairMap, hso]
      ring

/-- **The average for one pair of replicas at the decoupled endpoint.** The product of the last
spins of `n` replicas, times the cavity kernel of the pair `j`, has the average `T l β² m`. Here `l`
is the number of spins that remain when equal spins cancel (`exists_finset_prod_mul_pair_eq`), and
`m` is the average of `R⁻₁₂ - q` for the system without the last spin. -/
private theorem integral_prod_last_spin_mul_kernel_eq (N n : ℕ) (β q h : ℝ) {T : ℕ → ℝ}
    (hT : ∀ k, T k = ∫ z, Real.tanh (β * z * √q + h) ^ k ∂gaussianReal 0 1) {m : ℝ}
    (hm : m = ∫ g', ∫ ρ : Fin 2 → Fin N → ℤˣ, ((N + 1 : ℝ)⁻¹ *
        ((fun i : Fin N => (ρ 0 i : ℝ)) ⬝ᵥ fun i : Fin N => (ρ 1 i : ℝ)) - q)
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (fun r : Fin N → ℤˣ =>
        (√(N + 1))⁻¹ * β * (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
          h * ∑ i : Fin N, (r i : ℝ)))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) (j : SKCavityReplicaPair n) :
    ∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ,
          (∏ r : Fin n, ((τ (some (some r)) (Fin.last N) : ℤˣ) : ℝ)) *
            skCavityPathKernel N β q (τ (skCavityReplicaPairMap j).1)
              (τ (skCavityReplicaPairMap j).2)
        ∂(Measure.pi fun _ : Option (Option (Fin n)) => Measure.count.tilted
          (skCavityPathEnergy N β q h (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) =
      T (match j with
        | Sum.inl _ => n - 2
        | Sum.inr (Sum.inl _) => n
        | Sum.inr (Sum.inr _) => n + 2) * (β ^ 2 * m) := by
  obtain ⟨S, hS, hprod⟩ := exists_finset_prod_mul_pair_eq n j
  have h1 := sk_cavity_decoupled_endpoint_replicas N β q h S fun ρ =>
    β ^ 2 * ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (ρ (skCavityReplicaPairMap j).1 i : ℝ)) ⬝ᵥ
      fun i : Fin N => (ρ (skCavityReplicaPairMap j).2 i : ℝ)) - q)
  simp only [hS, ← hT, integral_const_mul] at h1
  have h2 := Matrix.injective_pair_iff_ne.2 (skCavityReplicaPair_ne j)
  rw [hm]
  refine Eq.trans ?_ (h1.trans (congrArg (T _ * ·) (congrArg (β ^ 2 * ·)
    (integral_congr_ae (ae_of_all _ fun g' => ?_)))))
  · refine integral_congr_ae (ae_of_all _ fun g' => integral_congr_ae (ae_of_all _ fun ω =>
      integral_congr_ae (ae_of_all _ fun τ => ?_)))
    have h3 := hprod (fun a => ((τ a (Fin.last N) : ℤˣ) : ℝ)) fun a => by
      rcases Int.units_eq_one_or (τ a (Fin.last N)) with h | h <;> simp [h]
    simp only [skCavityPathKernel_def]
    rw [← h3]
    ring
  · exact integral_pi_comp_injective _ h2 (fun ρ : Fin 2 → Fin N → ℤˣ => (N + 1 : ℝ)⁻¹ *
      ((fun i : Fin N => (ρ 0 i : ℝ)) ⬝ᵥ fun i : Fin N => (ρ 1 i : ℝ)) - q)
      (measurable_of_finite _).aestronglyMeasurable

/-- **The spin of one site in `n` replicas: first order expansion.** Let `ε_r` be the last spin of
the replica `r`, let `T k = 𝔼 tanh^k (β √q Z + h)`, and let `m⁻` be the average of `R⁻₁₂ - q` for
the system without the last spin. For `q ∈ [0, 1]`
`|ν(ε_1 ⋯ ε_n) - T n - β² (n (n - 1) / 2 T (n - 2) - n² T n + n (n + 1) / 2 T (n + 2)) m⁻|` is at
most `K(n, β) ν((R₁₂ - q)²)`. -/
theorem abs_sk_avg_prod_last_spin_sub_le (N n : ℕ) (β q h : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν : skReplicaAverage% N β h ν n)
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν₂ : skReplicaAverage% N β h ν₂ 2)
    {T : ℕ → ℝ} (hT : ∀ k, T k = ∫ z, Real.tanh (β * z * √q + h) ^ k ∂gaussianReal 0 1) {m : ℝ}
    (hm : m = ∫ g', ∫ ρ : Fin 2 → Fin N → ℤˣ, ((N + 1 : ℝ)⁻¹ *
        ((fun i : Fin N => (ρ 0 i : ℝ)) ⬝ᵥ fun i : Fin N => (ρ 1 i : ℝ)) - q)
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (fun r : Fin N → ℤˣ =>
        (√(N + 1))⁻¹ * β * (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
          h * ∑ i : Fin N, (r i : ℝ)))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) :
    |ν (fun σ => ∏ r, ((σ r (Fin.last N) : ℤˣ) : ℝ)) - T n -
        β ^ 2 * ((n : ℝ) * (n - 1) / 2 * T (n - 2) - n ^ 2 * T n +
          (n : ℝ) * (n + 1) / 2 * T (n + 2)) * m| ≤
      4 * (n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2 * β ^ 4 * Real.exp (4 * ((n : ℝ) + 4) ^ 2 * β ^ 2) *
        ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2) := by
  have key := sk_cavity_nu_sub_nu_zero_sub_deriv_le_of_abs_le N n β q h hq
    (fun σ => ∏ r, ((σ r (Fin.last N) : ℤˣ) : ℝ)) (A := 1) fun σ => by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => Int.abs_units_cast_le_one _
  have Z := sk_cavity_decoupled_endpoint_replicas N β q h (Finset.univ : Finset (Fin n))
    fun _ => (1 : ℝ)
  simp only [one_mul, integral_const, probReal_univ, one_smul, mul_one, Finset.card_univ,
    Fintype.card_fin, ← hT] at Z
  let K := skCavityPathKernel N β q
  let E : (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) → (Fin (N + 1) → ℤˣ) → ℝ :=
    skCavityPathEnergy N β q h (π / 2)
  let f : (Option (Option (Fin n)) → Fin (N + 1) → ℤˣ) → ℝ := fun τ =>
    ∏ r : Fin n, ((τ (some (some r)) (Fin.last N) : ℤˣ) : ℝ)
  have hEm (a : Fin (N + 1) → ℤˣ) :
      Measurable (fun x : (FinPairs N → ℝ) × ((Fin N → ℝ) × ℝ) => E x.1 x.2 a) :=
    measurable_skCavityPathEnergy N β q h (π / 2) a
  have hsum : ∀ τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ,
      f τ * ((∑ p : Fin n × Fin n with p.1 < p.2, K (τ (some (some p.1))) (τ (some (some p.2)))) -
          (n : ℝ) * ∑ r : Fin n, K (τ (some (some r))) (τ (some none)) +
          (n : ℝ) * ((n : ℝ) + 1) / 2 * K (τ (some none)) (τ none)) =
        ∑ j, skCavityReplicaPairWeight n j *
          (f τ * K (τ (skCavityReplicaPairMap j).1) (τ (skCavityReplicaPairMap j).2)) := fun τ => by
    rw [← MeasureTheory.replicaPairCombination_fin n K τ]
    exact sk_cavity_signed_pair_mul_sum K τ (f τ)
  have hderiv := integral_nested_gibbs_finset_sum
    (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
    ((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1)) E hEm Finset.univ
    (skCavityReplicaPairWeight n) fun j τ =>
      f τ * K (τ (skCavityReplicaPairMap j).1) (τ (skCavityReplicaPairMap j).2)
  have hpair := integral_prod_last_spin_mul_kernel_eq N n β q h hT hm
  simp only [f, K, E, hpair, ← hsum] at hderiv
  dsimp only at key
  rw [← hν, ← hν₂, mul_one] at key
  rw [Z, hderiv] at key
  refine le_of_eq_of_le (congrArg abs (sub_right_inj.2 ?_)) key
  simp only [Fintype.sum_sum_type, skCavityReplicaPairWeight, Finset.sum_const, Finset.card_univ,
    TauCeti.card_finStrictUpper, Fintype.card_fin, nsmul_eq_mul, Nat.cast_choose_two,
    Fintype.card_unit, Nat.cast_one]
  ring

/-- **The overlap without the last spin.** The average of `R⁻₁₂ - q` for the system without the last
spin differs from `ν(R₁₂ - q)` by a quantity of the order of `ν((R₁₂ - q)²) + 1 / M`, where
`M = N + 1` is the number of spins. -/
private theorem abs_sk_avg_overlap_sub_old_le (N : ℕ) (β q h : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (ν : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν : skReplicaAverage% N β h ν 2) :
    |ν (fun σ => (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) -
      ∫ g', ∫ ρ : Fin 2 → Fin N → ℤˣ, ((N + 1 : ℝ)⁻¹ *
        ((fun i : Fin N => (ρ 0 i : ℝ)) ⬝ᵥ fun i : Fin N => (ρ 1 i : ℝ)) - q)
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (fun r : Fin N → ℤˣ =>
        (√(N + 1))⁻¹ * β * (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
          h * ∑ i : Fin N, (r i : ℝ)))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)| ≤
    (1 + 12 * β ^ 2 * Real.exp (64 * β ^ 2)) *
      (ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2) + 1 / (N + 1)) := by
  obtain ⟨-, -, -, hconst⟩ := sk_replica_avg_calculus N 2 β h ν hν
  have h1 := sk_old_spin_compare N 2 β q h (fixedPoint_mem_Icc hfix) (fun ρ => (N + 1 : ℝ)⁻¹ *
    ((fun i : Fin N => (ρ 0 i : ℝ)) ⬝ᵥ fun i : Fin N => (ρ 1 i : ℝ)) - q) ν hν ν hν .two_two
  -- the last spin changes the overlap by at most `1 / M`
  have h2 := (abs_sk_avg_sub_avg_le N 2 β h ν hν (f := fun σ => (N + 1 : ℝ)⁻¹ *
      ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q)
    (g := fun σ => (N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ 0 i.castSucc : ℝ)) ⬝ᵥ
      fun i : Fin N => (σ 1 i.castSucc : ℝ)) - q) (G := fun _ => (N + 1 : ℝ)⁻¹) fun σ => by
    rw [sub_sub_sub_cancel_right, abs_sub_comm]
    exact abs_cavity_overlap_sub_overlap_le N (σ 0) (σ 1)).trans_eq (hconst _)
  have h3 := sk_avg_abs_cavity_overlap_sub_pow_le (q := q) hν hν (show (0 : Fin 2) ≠ 1 by decide) 2
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h1 h3
  have hM : (N + 1 : ℝ)⁻¹ ^ 2 ≤ (N + 1 : ℝ)⁻¹ :=
    pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by simp)) two_ne_zero
  have hU := sk_avg_nonneg N β h 2 ν hν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) =>
    (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2) fun σ => sq_nonneg _
  have hW := sk_avg_nonneg N β h 2 ν hν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N =>
    (σ 0 i.castSucc : ℝ)) ⬝ᵥ fun i : Fin N => (σ 1 i.castSucc : ℝ)) - q) ^ 2) fun σ => sq_nonneg _
  refine (abs_sub_le _ _ _).trans ((add_le_add h2 h1).trans ?_)
  rw [one_div]
  generalize ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
    fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2) = U at h3 hU ⊢
  generalize ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ 0 i.castSucc : ℝ)) ⬝ᵥ
    fun i : Fin N => (σ 1 i.castSucc : ℝ)) - q) ^ 2) = W at h3 hW ⊢
  have h4 : √W * √U ≤ 3 / 2 * (U + (N + 1 : ℝ)⁻¹) := by
    nlinarith [sq_nonneg (√W - √U), Real.sq_sqrt hW, Real.sq_sqrt hU]
  have h5 := mul_le_mul_of_nonneg_left h4
    (show 0 ≤ 8 * (β ^ 2 * Real.exp (64 * β ^ 2)) by positivity)
  norm_num at h5 ⊢
  linarith

/-- The coefficient of the first moment of the overlap in `abs_sk_avg_prod_last_spin_sub_le` is at
most `2 n²`. -/
private theorem abs_spin_product_coefficient_le (n : ℕ) {T : ℕ → ℝ} (hT1 : ∀ k, |T k| ≤ 1) :
    |(n : ℝ) * (n - 1) / 2 * T (n - 2) - n ^ 2 * T n + (n : ℝ) * (n + 1) / 2 * T (n + 2)| ≤
      2 * (n : ℝ) ^ 2 := by
  have i1 : 0 ≤ (n : ℝ) * (n - 1) / 2 := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have i2 : 0 ≤ (n : ℝ) * (n + 1) / 2 := by positivity
  have i3 : 0 ≤ (n : ℝ) ^ 2 := by positivity
  have j1 := mul_le_mul_of_nonneg_left (hT1 (n - 2)) i1
  have j2 := mul_le_mul_of_nonneg_left (hT1 n) i3
  have j3 := mul_le_mul_of_nonneg_left (hT1 (n + 2)) i2
  rw [← abs_of_nonneg i1, ← abs_mul, abs_of_nonneg i1] at j1
  rw [← abs_of_nonneg i3, ← abs_mul, abs_of_nonneg i3] at j2
  rw [← abs_of_nonneg i2, ← abs_mul, abs_of_nonneg i2] at j3
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  linarith

/-- **The expansions for all numbers of replicas, with one bounded coefficient.** There is `m` such
that the expansion of `abs_sk_avg_prod_last_spin_sub_le` holds for every number `n` of replicas, and
`|1 - β² (1 - 4q + 3 T 4)| |m|` is of the order `ν((R₁₂ - q)²) + 1 / M`. The number `m` is the
average of `R⁻₁₂ - q` for the system without the last spin, and the bound for `m` is the expansion
for two replicas: symmetry between the sites gives `ν(ε_1 ε_2) = ν(R₁₂)`. -/
private theorem exists_abs_sk_avg_prod_last_spin_sub_le (N : ℕ) {β q h : ℝ} {T : ℕ → ℝ}
    (hT : ∀ k, T k = ∫ z, Real.tanh (β * √q * z + h) ^ k ∂gaussianReal 0 1) (hfix : T 2 = q)
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν₂ : skReplicaAverage% N β h ν₂ 2) {U : ℝ}
    (hU : ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2) = U) :
    ∃ m : ℝ, |1 - β ^ 2 * (1 - 4 * q + 3 * T 4)| * |m| ≤
        (1 + 12 * β ^ 2 * Real.exp (64 * β ^ 2) +
          4 * 2 ^ 2 * (2 + 2) ^ 2 * β ^ 4 * Real.exp (4 * (2 + 4) ^ 2 * β ^ 2)) *
            (U + 1 / (N + 1)) ∧
      ∀ (n : ℕ) (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ), skReplicaAverage% N β h ν n →
        |ν (fun σ => ∏ r, ((σ r (Fin.last N) : ℤˣ) : ℝ)) - T n -
          β ^ 2 * ((n : ℝ) * (n - 1) / 2 * T (n - 2) - n ^ 2 * T n +
            (n : ℝ) * (n + 1) / 2 * T (n + 2)) * m| ≤
        4 * (n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2 * β ^ 4 * Real.exp (4 * ((n : ℝ) + 4) ^ 2 * β ^ 2) *
          U := by
  have hfix' := (hT 2).symm.trans hfix
  have key (n : ℕ) (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν : skReplicaAverage% N β h ν n) :=
    abs_sk_avg_prod_last_spin_sub_le N n β q h (fixedPoint_mem_Icc hfix') ν hν ν₂ hν₂ (T := T)
      (fun k => by rw [hT, integral_tanh_pow_mul_z_sqrt_eq]) rfl
  rw [hU] at key
  refine ⟨_, ?_, key⟩
  have h1 := abs_sk_avg_overlap_sub_old_le N β q h hfix' ν₂ hν₂
  have h2 := key 2 ν₂ hν₂
  have hsite := sk_overlap_mul_eq_last_site_of_perm N 2 β h q ν₂ hν₂ 0 1 (fun _ => 1)
    fun _ _ => rfl
  simp only [mul_one] at hsite
  obtain ⟨hadd, -, -, hconst⟩ := sk_replica_avg_calculus N 2 β h ν₂ hν₂
  rw [hsite, hU] at h1
  generalize (∫ g' : FinPairs N → ℝ, _ ∂_ : ℝ) = m at h1 h2 ⊢
  have e1 : ν₂ (fun σ => ∏ r, ((σ r (Fin.last N) : ℤˣ) : ℝ)) =
      ν₂ (fun σ => ((σ 0 (Fin.last N) : ℤˣ) : ℝ) * ((σ 1 (Fin.last N) : ℤˣ) : ℝ) - q) + q := by
    simp only [Fin.prod_univ_two, sub_eq_add_neg, hadd, hconst]
    ring
  rw [e1] at h2
  generalize ν₂ (fun σ => ((σ 0 (Fin.last N) : ℤˣ) : ℝ) * ((σ 1 (Fin.last N) : ℤˣ) : ℝ) - q) = r
    at h1 h2
  have hT0 : T 0 = 1 := by simp [hT]
  have e2 : (1 - β ^ 2 * (1 - 4 * q + 3 * T 4)) * m =
      -(r - m) + (r + q - T 2 - β ^ 2 * (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) / 2 * T (2 - 2) -
        ((2 : ℕ) : ℝ) ^ 2 * T 2 + ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1) / 2 * T (2 + 2)) * m) := by
    simp only [Nat.sub_self, hT0, hfix, Nat.reduceAdd]
    push_cast
    ring
  rw [← abs_mul, e2, add_mul _ _ (U + _)]
  refine (abs_add_le _ _).trans (add_le_add (by rwa [abs_neg]) (h2.trans ?_))
  push_cast
  gcongr
  exact le_add_of_nonneg_right (by positivity)

/-- **The first moments of the spins, with uniform constants.** Let `q = 𝔼 tanh² (β √q Z + h)` and
`q̂ = 𝔼 tanh⁴ (β √q Z + h)`, and suppose that `D₂ = 1 - β² (1 - 4q + 3q̂)` satisfies `δ ≤ |D₂|`. For
the SK model with `N + 1` spins and `n` replicas, the average of the product of the spins of one
site is `𝔼 tanh^n (β √q Z + h)`, up to the error `K (𝔼 ⟨(R₁₂ - q)²⟩ + 1 / (N + 1))`. The constant
`K` depends only on `n`, on `δ > 0` and on an upper bound for `β²`.

For two replicas the first order expansion is an equation for `𝔼 ⟨R₁₂ - q⟩` with the coefficient
`D₂`. For `n` replicas the expansion bounds the error by a multiple of the solution. -/
theorem exists_forall_abs_sk_avg_prod_last_spin_sub_le (B : ℝ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ K ≥ 0, ∀ {β h q : ℝ}, β ^ 2 ≤ B →
      ∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q →
      δ ≤ |1 - β ^ 2 * (1 - 4 * q +
        3 * ∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1)| → ∀ (N : ℕ)
      (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ), skReplicaAverage% N β h ν n →
      ∀ (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ), skReplicaAverage% N β h ν₂ 2 →
      |ν (fun σ => ∏ r, ((σ r (Fin.last N) : ℤˣ) : ℝ)) -
          ∫ z, Real.tanh (β * √q * z + h) ^ n ∂gaussianReal 0 1| ≤
        K * (ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2) + 1 / (N + 1)) := by
  obtain ⟨B', hB', hBB⟩ : ∃ B' : ℝ, 0 ≤ B' ∧ B ≤ B' := ⟨max B 0, le_max_right _ _, le_max_left _ _⟩
  let k : ℕ → ℝ → ℝ := fun n x =>
    4 * (n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2 * x ^ 2 * Real.exp (4 * ((n : ℝ) + 4) ^ 2 * x)
  let a : ℝ → ℝ := fun x => 1 + 12 * x * Real.exp (64 * x) + k 2 x
  let G : ℝ → ℝ := fun x => x * (2 * (n : ℝ) ^ 2) * (a x / δ) + k n x
  refine ⟨G B', by positivity, fun {β h q} hβ hfix hD N ν hν ν₂ hν₂ => ?_⟩
  have hG : G (β ^ 2) ≤ G B' := by
    have := hβ.trans hBB
    dsimp only [G, a, k]
    gcongr
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, ∀ k, T k = ∫ z, Real.tanh (β * √q * z + h) ^ k ∂gaussianReal 0 1 :=
    ⟨_, fun _ => rfl⟩
  have hT1 (k : ℕ) : |T k| ≤ 1 := by
    rw [hT, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun z => ?_)).trans_eq (by simp)
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one _).le
  have hU := sk_avg_nonneg N β h 2 ν₂ hν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) =>
    (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2) fun σ => sq_nonneg _
  obtain ⟨m, hm, H⟩ := exists_abs_sk_avg_prod_last_spin_sub_le N hT ((hT 2).trans hfix) ν₂ hν₂ rfl
  have h1 := H n ν hν
  rw [← hT 4] at hD
  rw [← hT n]
  generalize ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
    fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2) = U at hm h1 hU ⊢
  set V := U + 1 / ((N : ℝ) + 1) with hV
  have hUV : U ≤ V := le_add_of_nonneg_right (by positivity)
  have hmV : |m| ≤ a (β ^ 2) / δ * V := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]
    refine (mul_le_mul_of_nonneg_right hD (abs_nonneg _)).trans (hm.trans_eq ?_)
    simp only [a, k]
    push_cast
    ring
  set c := (n : ℝ) * (n - 1) / 2 * T (n - 2) - n ^ 2 * T n + (n : ℝ) * (n + 1) / 2 * T (n + 2)
  calc |ν (fun σ => ∏ r, ((σ r (Fin.last N) : ℤˣ) : ℝ)) - T n| ≤ |β ^ 2 * c * m| +
        |ν (fun σ => ∏ r, ((σ r (Fin.last N) : ℤˣ) : ℝ)) - T n - β ^ 2 * c * m| := by
        have h2 := abs_add_le (β ^ 2 * c * m)
          (ν (fun σ => ∏ r, ((σ r (Fin.last N) : ℤˣ) : ℝ)) - T n - β ^ 2 * c * m)
        rwa [add_sub_cancel] at h2
    _ ≤ β ^ 2 * (2 * (n : ℝ) ^ 2) * (a (β ^ 2) / δ * V) + k n (β ^ 2) * V := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg β)]
        refine add_le_add ?_ (h1.trans ?_)
        · gcongr
          exact abs_spin_product_coefficient_le n hT1
        · rw [show β ^ 4 = (β ^ 2) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left hUV (by positivity)
    _ = G (β ^ 2) * V := by dsimp only [G]; ring
    _ ≤ G B' * V := mul_le_mul_of_nonneg_right hG (hU.trans hUV)

end SpinGlasses
