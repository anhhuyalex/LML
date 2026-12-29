/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiCoordinates
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.CavityPath
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import TauCeti.Analysis.Real.Sqrt
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityContraction
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityInterpolation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCavityTaylor
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.ReplicaAverage

/-!
# Higher-order cavity errors (Talagrand, Section 1.10)

A truncated centered overlap contributes one inverse square root of the system size.
We use the uniform overlap moments of a uniformly replica symmetric set, the exact last-spin split,
and the existing cavity Taylor estimates of Section 1.8. All constants are chosen before
`N`; the number of sites is `N + 1`, including when `N = 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Eq. (1.296), even powers.** Truncating the last site and moving the centering `q` by at most
`L / (N+1)` preserve the uniform moment scale, for any two distinct replicas in any finite replica
type. -/
theorem sk_cavity_dev_even_moment_shift_le
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ) (k : ℕ)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q q' : ℝ),
      (β, h, q) ∈ Θ → ∀ (N : ℕ) {R : Type*} [Fintype R] (x y : R), x ≠ y →
      |q - q'| ≤ L / ((N : ℝ) + 1) →
      ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : R → Fin (N + 1) → ℤˣ,
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ x i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ y i.castSucc : ℝ)) - q') ^ (2 * k)
          ∂(Measure.pi fun _ : R => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
              h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤
        K / ((N : ℝ) + 1) ^ k := by
  obtain ⟨K, hK0, hK⟩ := hΘ.exists_moment_le k
  refine ⟨2 ^ (2 * k - 1) * (K + (L + 1) ^ (2 * k)), by positivity, ?_⟩
  intro β h q q' hx N R _ x y hxy hq
  let E := fun (g : FinPairs (N + 1) → ℝ) (a : Fin (N + 1) → ℤˣ) =>
    (Real.sqrt (N + 1))⁻¹ * β *
      (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
      h * ∑ i : Fin (N + 1), (a i : ℝ)
  have hE (a : Fin (N + 1) → ℤˣ) : AEMeasurable (fun g => E g a)
      (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) :=
    Measurable.aemeasurable (by fun_prop)
  let D := fun (a b : Fin (N + 1) → ℤˣ) =>
    (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (a i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (b i : ℝ)) - q
  have hpt (σ : R → Fin (N + 1) → ℤˣ) := abs_pow_le_of_abs_sub_le (c := (L + 1) / ((N : ℝ) + 1))
    (y := (N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ x i.castSucc : ℝ)) ⬝ᵥ
      fun i : Fin N => (σ y i.castSucc : ℝ)) - q') (x := D (σ x) (σ y)) (by
      have hl : |(N + 1 : ℝ)⁻¹ * ((σ x (Fin.last N) : ℝ) * (σ y (Fin.last N) : ℝ))| =
          1 / ((N : ℝ) + 1) := by
        rw [← mul_assoc, Int.abs_mul_units_cast_mul_units_cast, abs_of_nonneg (by positivity),
          one_div]
      rw [add_div, ← hl]
      refine (congrArg abs ?_).trans_le ((abs_sub _ _).trans (add_le_add_left hq _))
      dsimp only [D]
      rw [sk_overlap_succ_eq_cavity]
      ring) (2 * k)
  simp only [(even_two_mul k).pow_abs] at hpt
  have hm := hK β h q hx N
  rw [← integral_congr_ae (ae_of_all _ fun g =>
    integral_pi_pair_eq_of_aestronglyMeasurable (Measure.count.tilted (E g)) hxy
      (zero_ne_one' (Fin 2)) (fun a b => D a b ^ (2 * k))
      (measurable_of_finite _).aestronglyMeasurable)] at hm
  have hsum := integral_gibbs_finset_sum (R := R) _ E hE univ
    (fun _ : Bool => (2 : ℝ) ^ (2 * k - 1)) fun b σ =>
    if b then D (σ x) (σ y) ^ (2 * k) else ((L + 1) / ((N : ℝ) + 1)) ^ (2 * k)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, integral_const,
    probReal_univ, one_smul, ← mul_add] at hsum
  refine (integral_gibbs_mono _ E hE hpt).trans (hsum.trans_le ?_)
  rw [mul_div_assoc, div_pow, add_div]
  gcongr
  · exact le_add_of_nonneg_left (Nat.cast_nonneg N)
  · omega

/-- The squared product estimate is stable when the common centering shifts by
at most `L / (N+1)`. Pairs may share indices; only the endpoints in each pair differ. -/
theorem sk_cavity_prod_sq_shift_le
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ) (k : ℕ)
    (M L : ℝ) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q q' : ℝ),
      (β, h, q) ∈ Θ → ∀ (N n : ℕ) (x y : Fin k → Fin n),
      (∀ j, x j ≠ y j) → |q - q'| ≤ L / ((N : ℝ) + 1) → ∀ W : (Fin n → Fin (N + 1) → ℤˣ) → ℝ,
      (∀ σ, |W σ| ≤ M) →
      ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ,
          (W σ * ∏ j : Fin k, ((N + 1 : ℝ)⁻¹ *
            ((fun i : Fin N => (σ (x j) i.castSucc : ℝ)) ⬝ᵥ
              fun i : Fin N => (σ (y j) i.castSucc : ℝ)) - q')) ^ 2
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
              h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤
        K / ((N : ℝ) + 1) ^ k := by
  by_cases hk : k = 0
  · subst k
    refine ⟨M ^ 2 + 1, by positivity, fun β h q q' _ N n x y _ _ W hW => ?_⟩
    simp only [Fin.prod_univ_zero, mul_one, pow_zero, div_one]
    have hpt (σ : Fin n → Fin (N + 1) → ℤˣ) : W σ ^ 2 ≤ M ^ 2 + 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hW σ) 2
      rw [sq_abs] at this
      linarith
    exact (integral_integral_sk_replica_mono N n β h hpt).trans_eq (by simp)
  obtain ⟨C, hC0, hC⟩ := sk_cavity_dev_even_moment_shift_le hΘ k L hL
  refine ⟨M ^ 2 * k * C + 1, by positivity, ?_⟩
  intro β h q q' hx N n x y hxy hshift W hW
  let D : Fin k → (Fin n → Fin (N + 1) → ℤˣ) → ℝ := fun j σ =>
    (N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ (x j) i.castSucc : ℝ)) ⬝ᵥ
      fun i : Fin N => (σ (y j) i.castSucc : ℝ)) - q'
  have hpt (σ : Fin n → Fin (N + 1) → ℤˣ) :
      (W σ * ∏ j : Fin k, D j σ) ^ 2 ≤ ∑ j : Fin k, M ^ 2 * D j σ ^ (2 * k) := by
    have he : (∏ j : Fin k, D j σ) ^ 2 ≤ ∑ j : Fin k, D j σ ^ (2 * k) := by
      have hp := prod_abs_le_sum_pow (Finset.univ : Finset (Fin k))
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hk)))
        (fun j => D j σ ^ 2)
      simpa only [abs_pow, sq_abs, Finset.prod_pow, Finset.card_univ,
        Fintype.card_fin, ← pow_mul] using hp
    rw [mul_pow, ← mul_sum]
    exact mul_le_mul (sq_le_sq' (abs_le.1 (hW σ)).1 (abs_le.1 (hW σ)).2) he (sq_nonneg _)
      (sq_nonneg _)
  refine (integral_integral_sk_replica_mono N n β h hpt).trans ?_
  rw [integral_gibbs_finset_sum _ _ fun a => Measurable.aemeasurable (by fun_prop)]
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (hC β h q q' hx N (x j) (y j) (hxy j) hshift) (sq_nonneg M)).trans ?_
  refine Eq.trans_le (b := M ^ 2 * k * C / ((N : ℝ) + 1) ^ k) ?_
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Eq. (1.297), squared form.** A bounded factor times a product of `k` truncated
centered overlaps has second moment at most `K / (N+1)^k`. Replica pairs may repeat and
share indices; only the two indices within each pair must be distinct. -/
theorem sk_cavity_prod_sq_le {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ) (k : ℕ)
    (M : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q : ℝ),
      (β, h, q) ∈ Θ → ∀ (N n : ℕ) (x y : Fin k → Fin n),
      (∀ j, x j ≠ y j) → ∀ W : (Fin n → Fin (N + 1) → ℤˣ) → ℝ,
      (∀ σ, |W σ| ≤ M) →
      ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ,
          (W σ * ∏ j : Fin k, ((N + 1 : ℝ)⁻¹ *
            ((fun i : Fin N => (σ (x j) i.castSucc : ℝ)) ⬝ᵥ
              fun i : Fin N => (σ (y j) i.castSucc : ℝ)) - q)) ^ 2
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
              h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤
        K / ((N : ℝ) + 1) ^ k := by
  obtain ⟨K, hK, hbound⟩ := sk_cavity_prod_sq_shift_le hΘ k M 0 (le_refl 0)
  refine ⟨K, hK, ?_⟩
  intro β h q hx N n x y hxy W hW
  exact hbound β h q q hx N n x y hxy (by simp) W hW

/-- The size of the error in Hölder's inequality with exponents two: if `x ≤ H / mᵏ` and
`y ≤ A / mʲ` then `c' √x √y` is at most `c √H √A / m^((k+j)/2)` for `c' ≤ c`. -/
private theorem mul_sqrt_mul_sqrt_le_div_rpow {c c' x y H A m : ℝ} (hc : 0 ≤ c) (hcc : c' ≤ c)
    (hm : 0 < m) (hH : 0 ≤ H) (hA : 0 ≤ A) {k j : ℕ} (hx : x ≤ H / m ^ k) (hy : y ≤ A / m ^ j) :
    c' * (√x * √y) ≤ c * √H * √A / m ^ (((k + j : ℕ) : ℝ) / 2) := by
  have hs {a : ℝ} (ha : 0 ≤ a) (i : ℕ) : √(a / m ^ i) = √a / √m ^ i := by
    rw [Real.sqrt_div ha, Real.sqrt_pow hm.le]
  refine (mul_le_mul hcc (mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity) hc).trans_eq ?_
  have hr : m ^ (((k + j : ℕ) : ℝ) / 2) = √m ^ k * √m ^ j := by
    rw [Real.rpow_div_two_eq_sqrt _ hm.le, Real.rpow_natCast, pow_add]
  rw [hs hH, hs hA, hr]
  ring

/-- **Uniform Eqs. (1.298)--(1.299) from an observable's second-moment bound.**
Choose the constant before the temperature, field, fixed point, size and observable.
The parameters range over a uniformly replica symmetric set. -/
theorem sk_cavity_expansion_of_sq_le_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    (n k : ℕ) (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ →
      ∀ (N : ℕ) (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ),
      ∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ ^ 2
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤ H / ((N : ℝ) + 1) ^ k →
      ∀ ν ν₀ : ℝ,
      ν = ∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) →
      ν₀ = ∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n =>
          Measure.count.tilted (skCavityPathEnergy N β q h (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) →
    |ν - ν₀| ≤ C / ((N : ℝ) + 1) ^ (((k + 1 : ℕ) : ℝ) / 2) ∧
    |ν - ν₀ - ∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ,
          f (fun r => τ (some (some r))) *
            ((∑ p : Fin n × Fin n with p.1 < p.2,
                skCavityPathKernel N β q (τ (some (some p.1))) (τ (some (some p.2)))) -
              (n : ℝ) * ∑ r : Fin n, skCavityPathKernel N β q (τ (some (some r))) (τ (some none)) +
              (n : ℝ) * ((n : ℝ) + 1) / 2 * skCavityPathKernel N β q (τ (some none)) (τ none))
        ∂(Measure.pi fun _ : Option (Option (Fin n)) =>
          Measure.count.tilted (skCavityPathEnergy N β q h (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)| ≤
      C / ((N : ℝ) + 1) ^ (((k + 2 : ℕ) : ℝ) / 2) := by
  obtain ⟨A₀, hA₀, hbd⟩ := hΘ.exists_bound
  have hA₀0 : 0 < A₀ := one_pos.trans_le hA₀
  obtain ⟨A, hA0, hA⟩ := hΘ.exists_moment_le 1
  obtain ⟨B₄, hB₄0, hB₄⟩ := hΘ.exists_moment_le 2
  let c₁ := 2 * (n : ℝ) ^ 2 * A₀ * Real.exp (4 * ((n : ℝ) + 2) ^ 2 * A₀)
  let c₂ := 4 * (n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2 * A₀ ^ 2 *
    Real.exp (4 * ((n : ℝ) + 4) ^ 2 * A₀)
  let C₁ := c₁ * Real.sqrt H * Real.sqrt A
  let C₂ := c₂ * Real.sqrt H * Real.sqrt B₄
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂ + 1, by positivity, ?_⟩
  intro β h q hx N f hf ν ν₀ hν hν₀
  subst hν hν₀
  have hfix := hΘ.fixedPoint hx
  have h₁ := sk_cavity_nu_sub_nu_zero_le N n β q h (fixedPoint_mem_Icc hfix)
    f Real.HolderConjugate.two_two
  have h₂ := sk_cavity_nu_sub_nu_zero_sub_deriv_le N n β q h (fixedPoint_mem_Icc hfix)
    f Real.HolderConjugate.two_two
  have e4 (x : ℝ) : |x| ^ (2 * (2 : ℝ)) = x ^ 4 := by
    rw [show 2 * (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Even.pow_abs ⟨2, rfl⟩]
  simp only [Real.rpow_two, sq_abs, e4, ← Real.sqrt_eq_rpow] at h₁ h₂
  have hβle : β ^ 2 ≤ A₀ := (hbd hx).1
  have hβ4 : β ^ 4 ≤ A₀ ^ 2 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg β) hβle 2
  have hb₁ : 2 * (n : ℝ) ^ 2 * β ^ 2 *
      Real.exp (4 * ((n : ℝ) + 2) ^ 2 * β ^ 2) ≤ c₁ := by
    dsimp [c₁]
    gcongr
  have hb₂ : 4 * (n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2 * β ^ 4 *
      Real.exp (4 * ((n : ℝ) + 4) ^ 2 * β ^ 2) ≤ c₂ := by
    dsimp [c₂]
    gcongr
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  exact ⟨h₁.trans ((mul_sqrt_mul_sqrt_le_div_rpow hc₁ hb₁ hN hH hA0.le hf (hA β h q hx N)).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))),
    h₂.trans ((mul_sqrt_mul_sqrt_le_div_rpow hc₂ hb₂ hN hH hB₄0.le hf (hB₄ β h q hx N)).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity)))⟩

end SpinGlasses
