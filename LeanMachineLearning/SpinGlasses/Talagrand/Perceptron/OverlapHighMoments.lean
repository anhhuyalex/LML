/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingOverlapStep
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityEndpoint
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingOverlap
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKOverlapMoments
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingSmartPath
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint

/-!
# Higher moments and exponential concentration of the overlap (Talagrand Section 2.5, Theorem 2.5.1)

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.5, Theorem 2.5.1,
Eqs. (2.94)--(2.98).

For the `s`-interpolating Hamiltonian (2.76) on `N + 1` spins and `M` constraints at any
`s ∈ [0, 1]`, under assumption (2.7) and small load `α K(D) ≤ 1`, any solution `(q, r)` of (2.68)
satisfies
$$\forall k \ge 0, \quad
  \nu_s\!\left((R_{1,2} - q)^{2k}\right) \le \left(\frac{64 k}{N + 1}\right)^k.$$
Proving the bound uniformly over `s ∈ [0, 1]` establishes both Theorem 2.5.1 (`s = 1`) and the
uniformity exercise required in the proof of Theorem 2.5.3.

We also deduce an exponential square-moment corollary (an addition beyond the printed text):
for `0 ≤ c ≤ 1 / 200` (inside `c < 1 / (64 e)`),
$$\nu_s\!\left(\exp\!\left(c (N + 1) (R_{1,2} - q)^2\right)\right) \le 8.$$
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

/-! ### Zero-constraint (`M = 0`) case, Theorem 2.5.1, and exponential moment corollary -/

/-- **Higher overlap moments at `M = 0` constraints:** when `M = 0` (`q = 0, r = 0`), the
energy vanishes, so the law of the spins is uniform (`β = 0, q = 0, h = 0` in
`sk_overlap_moment_le`), giving `ν_s((R_{1,2} - 0)^{2k}) ≤ (64 k / (N + 1))^k` for all `k : ℕ`. -/
private lemma interpFieldAvg_overlap_pow_le_zero_constraints
    (N : ℕ) {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B) (s : ℝ) (k : ℕ) :
    interpFieldAvg u 0 s 0 0 (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
        (((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ) - 0) ^ (2 * k)) ≤
      (64 * (k : ℝ) / ((N : ℝ) + 1)) ^ k := by
  rcases k with _ | k
  · exact interpFieldAvg_le_of_forall_abs_le hu hB s 0 0 fun _ => by simp
  have hE (ω : ((Fin 0 → Fin (N + 1) → ℝ) × (Fin 0 → ℝ)) × (Fin (N + 1) → ℝ)) :
      interpSpinEnergy u s 0 0 ω = 0 := by
    funext x
    simp [interpSpinEnergy_def]
  rw [interpFieldAvg_eq_spin hu hB]
  simp only [hE, integral_const, probReal_univ, one_smul]
  have hsk := sk_overlap_moment_le N 0 0 0 ⟨le_rfl, zero_le_one⟩ (by simp) (by norm_num)
    (k + 1) (Nat.succ_pos k)
  dsimp only at hsk
  have hsk_zero (g : FinPairs (N + 1) → ℝ) :
      (fun a : Fin (N + 1) → ℤˣ =>
        (Real.sqrt (N + 1))⁻¹ * (0 : ℝ) *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          (0 : ℝ) * ∑ i : Fin (N + 1), (a i : ℝ)) =
        (0 : (Fin (N + 1) → ℤˣ) → ℝ) := by
    funext a; simp
  simp_rw [hsk_zero, integral_const, probReal_univ, one_smul] at hsk
  simpa only [dotProduct] using hsk

/-- **Talagrand Theorem 2.5.1 (Eq. (2.94)), uniformly along the `s`-interpolating path:**
Given `D ∈ ℝ`, there exists `K ≥ 0` (chosen before `N, M, s, u, q, r, k`) such that whenever `u`
satisfies (2.7), `(M / (N + 1)) * K ≤ 1`, `(q, r)` solves (2.68), and `s ∈ [0, 1]`, for every
`k : ℕ`:
$$\nu_s\!\left((R_{1,2} - q)^{2k}\right) \le \left(\frac{64 k}{N + 1}\right)^k.$$ -/
theorem integral_interpolating_overlap_pow_le (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        ∀ (k : ℕ),
        interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
            (((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ) - q) ^ (2 * k)) ≤
          (64 * (k : ℝ) / ((N : ℝ) + 1)) ^ k := by
  obtain ⟨K_der, hK_der0, h_der⟩ := exists_hasDerivAt_interpSP_abs_le_holder (Fin 2) D
  obtain ⟨K_dom, hK_dom0, h_dom⟩ := integral_interpSP_fin_two_le_two_mul_interpolating D
  refine ⟨max K_dom (32 * K_der), le_max_of_le_left hK_dom0, ?_⟩
  intro N M s hs u hd hb hα q r hq hr k
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  rcases M with _ | M
  · obtain rfl : r = 0 := by simp [hr]
    obtain rfl : q = 0 := by simp [hq]
    exact interpFieldAvg_overlap_pow_le_zero_constraints N hu.measurable (fun x => hu.le x) s k
  push_cast at hα hr
  have hα0 : 0 ≤ ((M : ℝ) + 1) / ((N : ℝ) + 1) := by positivity
  have hα_dom := (mul_le_mul_of_nonneg_left (le_max_left K_dom (32 * K_der)) hα0).trans hα
  have hα_der := (mul_le_mul_of_nonneg_left (le_max_right K_dom (32 * K_der)) hα0).trans hα
  have hqm : q ∈ Icc (0 : ℝ) 1 := hq ▸ integral_tanh_sq_sqrt_mem_Icc r
  have hr0 : 0 ≤ r := hr ▸ mul_nonneg hα0 (perceptronRhat_nonneg u q)
  have hv : ((s * r).toNNReal : ℝ) = s * (((M : ℝ) + 1) / ((N : ℝ) + 1) * perceptronRhat u q) := by
    rw [Real.coe_toNNReal _ (mul_nonneg hs.1 hr0), ← hr]
  have hmain := interpFieldAvg_partialOverlap_pow_le (N := N) (M := M + 1) hu.continuous hu.abs_le
    hs hr0 hq (K := ((M : ℝ) + 1) / ((N : ℝ) + 1) * K_der) (by linarith)
    (fun t ht f p₁ p₂ hp => h_der N M hs ht hqm r hd hb hv f hp)
    (fun t ht F hF => h_dom N M hs ht hqm r hd hb hα_dom hv F hF) k 0
  refine (congrArg _ (funext fun τ => ?_)).trans_le hmain
  have hIci : Finset.Ici (0 : Fin (N + 1)) = Finset.univ := by ext i; simp
  have hsum (g : Fin (N + 1) → ℝ) : ∑ i, (g i - q) = ∑ i, g i - ((N : ℝ) + 1) * q := by
    simp [Finset.sum_sub_distrib]
  rw [partialOverlap_def, hIci, hsum]
  field_simp

/-- **The interpolating law at `s = 1` is the law of the perceptron.** At `s = 1` the energy of the
interpolation does not contain the auxiliary fields, so they integrate out, in the Gibbs measure and
in the disorder. The test function `Φ` of the replicas `R` may depend on the patterns. -/
theorem integral_interpolating_eq_integral_perceptron {N M : ℕ} {R : Type*} [Fintype R]
    (u : ℝ → ℝ) (q r : ℝ) (Φ : (Fin M → Fin (N + 1) → ℝ) → (R → Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ),
        ∫ σ : R → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ), Φ ω.1.1 (fun l => (σ l).1)
          ∂(Measure.pi fun _ : R => ((Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
            (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted fun x =>
              (∑ j : Fin M, u (Real.sqrt 1 *
                  ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
                Real.sqrt (1 - 1) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j))) +
              ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - 1) * ω.2 i * Real.sqrt r)
        ∂(((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) =
      ∫ g : Fin M → Fin (N + 1) → ℝ, ∫ τ : R → Fin (N + 1) → ℤˣ, Φ g τ
        ∂(Measure.pi fun _ : R => (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted fun τ =>
          ∑ j, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g j i * ((τ i : ℤ) : ℝ)))
        ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) := by
  have h (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :=
    integral_pi_tilted_count_prod_sum (R := R) (fun _ : Fin M => gaussianReal 0 1)
      (fun τ : Fin (N + 1) → ℤˣ =>
        ∑ j, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((τ i : ℤ) : ℝ)))
      (fun _ _ _ => (0 : ℝ)) (fun _ _ => measurable_const) (fun _ => (0 : ℝ))
      (fun _ _ _ => le_rfl) (Φ ω.1.1)
  simp only [Finset.sum_const_zero, add_zero, integral_const, probReal_univ, Real.exp_zero,
    Real.log_one, smul_eq_mul, mul_one] at h
  simp only [Real.sqrt_one, one_mul, sub_self, Real.sqrt_zero, zero_mul, mul_zero, add_zero,
    Finset.sum_const_zero, h]
  exact (integral_fun_fst (f := fun p : (Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ) =>
      ∫ τ, Φ p.1 τ ∂(Measure.pi fun _ : R => Measure.count.tilted fun τ : Fin (N + 1) → ℤˣ =>
        ∑ j, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, p.1 j i * ((τ i : ℤ) : ℝ))))).trans
    (by rw [probReal_univ, one_smul]
        exact (integral_fun_fst (f := fun g : Fin M → Fin (N + 1) → ℝ =>
          ∫ τ, Φ g τ ∂(Measure.pi fun _ : R => Measure.count.tilted fun τ : Fin (N + 1) → ℤˣ =>
            ∑ j, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g j i * ((τ i : ℤ) : ℝ))))).trans
          (by rw [probReal_univ, one_smul]))

/-- **Talagrand Theorem 2.5.1 (Eq. (2.94)) for the original perceptron (`s = 1`):**
under (2.7), `(M / (N + 1)) * K ≤ 1`, and `(q, r)` solving (2.68), for every `k : ℕ`:
$$\nu\!\left((R_{1,2} - q)^{2k}\right) \le \left(\frac{64 k}{N + 1}\right)^k.$$ -/
theorem integral_perceptron_overlap_pow_le (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        ∀ (k : ℕ),
        ∫ g : Fin M → Fin (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
            (((N : ℝ) + 1)⁻¹ * ∑ i, ((σ 0 i : ℤ) : ℝ) * ((σ 1 i : ℤ) : ℝ) - q) ^ (2 * k)
            ∂(Measure.pi fun _ : Fin 2 =>
              (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
                fun τ : Fin (N + 1) → ℤˣ =>
                  ∑ j, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g j i * ((τ i : ℤ) : ℝ)))
            ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) ≤
          (64 * (k : ℝ) / ((N : ℝ) + 1)) ^ k := by
  obtain ⟨K, hK0, hK⟩ := integral_interpolating_overlap_pow_le D
  refine ⟨K, hK0, ?_⟩
  intro N M u hd hb hα q r hq hr k
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hs1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h := hK N M hs1 hd hb hα hq hr k
  exact (integral_interpolating_eq_integral_perceptron (N := N) (M := M) (R := Fin 2) u q r
    fun _ τ =>
    (((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ) - q) ^ (2 * k)).symm.trans_le h

/-- The `k`-th term of the exponential series with the moment bound `(64 k / L) ^ k` is at most
`(7 / 8) ^ k` when `c ≤ 1 / 200`, as `64 c e ≤ 7 / 8`. -/
private lemma pow_div_factorial_mul_moment_le {c L : ℝ} (hc : c ∈ Icc (0 : ℝ) (1 / 200))
    (hL : 0 < L) (k : ℕ) :
    (c * L) ^ k / (Nat.factorial k : ℝ) * (64 * (k : ℝ) / L) ^ k ≤ (7 / 8) ^ k := by
  have hc0 : 0 ≤ c := hc.1
  have hfac_pos : (0 : ℝ) < Nat.factorial k := by positivity
  have hL_cancel : (c * L) ^ k * (64 * (k : ℝ) / L) ^ k = (64 * c) ^ k * (k : ℝ) ^ k := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
  rw [div_mul_eq_mul_div, hL_cancel, div_le_iff₀ hfac_pos]
  have hkk : (k : ℝ) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp 1 ^ k := by
    simpa [← Real.exp_natCast_mul] using Real.pow_le_factorial_mul_exp (Nat.cast_nonneg k) k
  have h64ce : 64 * c * Real.exp 1 ≤ 7 / 8 := by
    have he3 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    nlinarith [hc.1, hc.2, Real.exp_pos 1]
  calc (64 * c) ^ k * (k : ℝ) ^ k
      ≤ (64 * c) ^ k * ((Nat.factorial k : ℝ) * Real.exp 1 ^ k) :=
        mul_le_mul_of_nonneg_left hkk (by positivity)
    _ = (64 * c * Real.exp 1) ^ k * (Nat.factorial k : ℝ) := by
        rw [mul_pow (64 * c)]; ring
    _ ≤ (7 / 8) ^ k * (Nat.factorial k : ℝ) := by gcongr

/-- **Exponential square-moment corollary of Theorem 2.5.1 (addition beyond Section 2.5):**
Given `D ∈ ℝ`, there exists `K ≥ 0` (the constant of Theorem 2.5.1) such that whenever `u` satisfies
(2.7), `(M / (N + 1)) * K ≤ 1`, `(q, r)` solves (2.68), `s ∈ [0, 1]`, and `0 ≤ c ≤ 1 / 200`
(so `64 c e ≤ 7 / 8 < 1`), the `s`-interpolating two-replica law satisfies
$$\nu_s\!\left(\exp\!\left(c (N + 1) (R_{1,2} - q)^2\right)\right) \le 8.$$ -/
theorem integral_interpolating_exp_overlap_sub_sq_le (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {s c : ℝ}, s ∈ Icc (0 : ℝ) 1 → c ∈ Icc (0 : ℝ) (1 / 200) →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
            Real.exp (c * ((N : ℝ) + 1) *
              (((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ) - q) ^ 2)) ≤ 8 := by
  obtain ⟨K, hK0, hK⟩ := integral_interpolating_overlap_pow_le D
  refine ⟨K, hK0, ?_⟩
  intro N M s c hs hc u hd hb hα q r hq hr
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hL : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let Q (τ : Fin 2 → Fin (N + 1) → ℤˣ) : ℝ :=
    ((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ) - q
  have hcL : 0 ≤ c * ((N : ℝ) + 1) := mul_nonneg hc.1 hL.le
  refine interpFieldAvg_exp_le hu.measurable hu.le s q r
    (Y := fun τ => c * ((N : ℝ) + 1) * Q τ ^ 2) (fun τ => mul_nonneg hcL (sq_nonneg _))
    (m := fun k => (7 / 8) ^ k) (fun n => ?_) fun k => ?_
  · refine (sum_le_hasSum (Finset.range n) (fun k _ => by positivity)
      (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num))).trans_eq ?_
    norm_num
  · have hpull (τ : Fin 2 → Fin (N + 1) → ℤˣ) :
        (c * ((N : ℝ) + 1) * Q τ ^ 2) ^ k / (Nat.factorial k : ℝ) =
          (c * ((N : ℝ) + 1)) ^ k / (Nat.factorial k : ℝ) * Q τ ^ (2 * k) := by
      rw [mul_pow, ← pow_mul]; ring
    have hmom : interpFieldAvg u M s q r (fun τ => Q τ ^ (2 * k)) ≤
        (64 * (k : ℝ) / ((N : ℝ) + 1)) ^ k := hK N M hs hd hb hα hq hr k
    simp only [hpull, interpFieldAvg_const_mul]
    exact (mul_le_mul_of_nonneg_left hmom
      (div_nonneg (pow_nonneg hcL _) (Nat.cast_nonneg _))).trans
      (pow_div_factorial_mul_moment_le hc hL k)

end SpinGlasses
