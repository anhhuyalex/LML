/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.InterpolationReplica
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKSmartPath
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ChebyshevAssociation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import LeanMachineLearning.SpinGlasses.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Latała's compensated functional (Talagrand, Lemma 1.4.5 and Corollaries 1.4.6-1.4.7)

This module proves the replica-decoupling inequality and the monotonicity of the compensated
exponential functional along a trigonometric Gaussian interpolation.  Everything is done for an
abstract nonnegative symmetric "overlap function" `A : α → α → ℝ` with constant diagonal and
`U σ τ = -κ (A σ τ - c)`; the Sherrington–Kirkpatrick instance
`A σ τ = (R(σ, τ) - q)²` is a consequence of Talagrand's Eq. (1.64).

## Main declarations

* `SpinGlasses.replica_decoupling_comb_nonneg`: pointwise (in the disorder) form of Lemma 1.4.5
  combined with the derivative formula of Lemma 1.4.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace SpinGlasses

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

variable [Finite α] [Nonempty α]

omit [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α] [Nonempty α] in
/-- The algebra of Lemma 1.4.5: for covariances `U = -κ (A - c)` with `A` symmetric and of constant
diagonal, the combination of Lemma 1.4.2 for two replicas `σ 0, σ 1` and two further replicas
`x, y` is `-κ (2 A(σ⁰,σ¹) - 4 A(σ⁰,x) - 4 A(σ¹,x) + 6 A(x,y))`; the constant `c` and the diagonal
cancel. -/
theorem replica_decoupling_comb_eq {A U : α → α → ℝ} {κ c a₀ : ℝ}
    (hAs : ∀ σ τ, A σ τ = A τ σ) (hAd : ∀ σ, A σ σ = a₀)
    (hU : ∀ σ τ, U σ τ = -κ * (A σ τ - c)) (φ : ℝ) (σ : Fin 2 → α) (x y : α) :
    φ * ((∑ r : Fin 2, ∑ r' : Fin 2, U (σ r) (σ r')) -
        2 * Fintype.card (Fin 2) * ∑ r : Fin 2, U (σ r) x - Fintype.card (Fin 2) * U x x +
        Fintype.card (Fin 2) * (Fintype.card (Fin 2) + 1) * U x y) =
      (-2 * κ) * (φ * A (σ 0) (σ 1)) + (4 * κ) * (φ * A (σ 0) x) + (4 * κ) * (φ * A (σ 1) x) +
        (-6 * κ) * (φ * A x y) := by
  simp only [Fin.sum_univ_two, Fintype.card_fin, hU, hAd, hAs (σ 1) (σ 0)]
  push_cast
  ring

/-- **Lemma 1.4.5 (replica decoupling) inside the derivative formula.**  For a Gibbs measure
`count.tilted f`, a nonnegative symmetric overlap function `A` with constant diagonal, covariances
`U σ τ = -κ (A σ τ - c)` with `κ ≥ 0`, and `u ≥ 0`, the combination of Lemma 1.4.2 for
`Φ(σ¹, σ²) = exp (u A(σ¹, σ²))` plus the moving-observable term `8 κ ⟨A exp (u A)⟩` is
nonnegative.  The proof is Chebyshev's association inequality
`⟨A⟩ ⟨exp (u A)⟩ ≤ ⟨A exp (u A)⟩` for the independent replicas `σ³, σ⁴`. -/
theorem replica_decoupling_comb_nonneg (f : α → ℝ) (A U : α → α → ℝ) (κ c a₀ u : ℝ)
    (hA0 : ∀ σ τ, 0 ≤ A σ τ) (hAs : ∀ σ τ, A σ τ = A τ σ) (hAd : ∀ σ, A σ σ = a₀)
    (hU : ∀ σ τ, U σ τ = -κ * (A σ τ - c)) (hκ : 0 ≤ κ) (hu : 0 ≤ u) :
    0 ≤ ∫ τ : Option (Option (Fin 2)) → α,
        Real.exp (u * A (τ (some (some 0))) (τ (some (some 1)))) *
          ((∑ r : Fin 2, ∑ r' : Fin 2, U (τ (some (some r))) (τ (some (some r')))) -
            2 * Fintype.card (Fin 2) * ∑ r : Fin 2, U (τ (some (some r))) (τ (some none)) -
            Fintype.card (Fin 2) * U (τ (some none)) (τ (some none)) +
            Fintype.card (Fin 2) * (Fintype.card (Fin 2) + 1) * U (τ (some none)) (τ none))
          ∂(Measure.pi fun _ : Option (Option (Fin 2)) => Measure.count.tilted f) +
      8 * κ * ∫ σ : Fin 2 → α, A (σ 0) (σ 1) * Real.exp (u * A (σ 0) (σ 1))
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted f) := by
  set μ : Measure α := Measure.count.tilted f with hμ
  have hprob : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hpt (τ : Option (Option (Fin 2)) → α) := replica_decoupling_comb_eq hAs hAd hU
    (Real.exp (u * A (τ (some (some 0))) (τ (some (some 1)))))
    (fun r => τ (some (some r))) (τ (some none)) (τ none)
  beta_reduce at hpt
  simp_rw [hpt]
  simp only [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
  -- the replicas `σ³ = τ (some none)` and `σ⁴ = τ none` are integrated out
  have h12 := integral_pi_comp_injective μ
    ((Option.some_injective _).comp (Option.some_injective (Fin 2)))
    (fun σ => Real.exp (u * A (σ 0) (σ 1)) * A (σ 0) (σ 1))
    (measurable_of_finite _).aestronglyMeasurable
  have h34 := integral_pi_option_option_mul μ
    (fun σ : Fin 2 → α => Real.exp (u * A (σ 0) (σ 1))) A
  have h13 (r : Fin 2) : 0 ≤ ∫ τ : Option (Option (Fin 2)) → α,
      Real.exp (u * A (τ (some (some 0))) (τ (some (some 1)))) * A (τ (some (some r)))
        (τ (some none)) ∂(Measure.pi fun _ => μ) :=
    integral_nonneg fun τ => mul_nonneg (Real.exp_pos _).le (hA0 _ _)
  -- Chebyshev's association inequality `⟨A⟩ ⟨exp (u A)⟩ ≤ ⟨A exp (u A)⟩`
  have hcheb : (∫ σ : Fin 2 → α, A (σ 0) (σ 1) ∂(Measure.pi fun _ => μ)) *
      ∫ σ : Fin 2 → α, Real.exp (u * A (σ 0) (σ 1)) ∂(Measure.pi fun _ => μ) ≤
      ∫ σ : Fin 2 → α, A (σ 0) (σ 1) * Real.exp (u * A (σ 0) (σ 1)) ∂(Measure.pi fun _ => μ) :=
    integral_comp_mul_integral_comp_le (X := fun σ : Fin 2 → α => A (σ 0) (σ 1))
      (f := id) (g := fun t => Real.exp (u * t)) monotone_id
      (fun a b hab => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hab hu))
      Integrable.of_finite Integrable.of_finite Integrable.of_finite
  rw [← integral_pi_fin_two μ (fun x y => A x y)] at h34
  simp only [Function.comp_apply, mul_comm (Real.exp _) (A _ _)] at h12 h34 h13 ⊢
  rw [h12, h34]
  have := mul_nonneg hκ (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (sub_nonneg.2 hcheb))
    (mul_nonneg zero_le_four (add_nonneg (h13 0) (h13 1))))
  linarith only [this]

section Compensated

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : α → Ω → ℝ}

/-- The observable `exp ((u - 4 κ cos² s) a)` of the compensated functional has the derivative
`8 κ sin s cos s · a exp ((u - 4 κ cos² s) a)` in `s`. -/
theorem hasDerivAt_exp_sub_mul_cos_sq_mul (u κ a s : ℝ) :
    HasDerivAt (fun s => Real.exp ((u - 4 * κ * Real.cos s ^ 2) * a))
      (8 * κ * Real.sin s * Real.cos s * (a * Real.exp ((u - 4 * κ * Real.cos s ^ 2) * a))) s :=
  ((((Real.hasDerivAt_cos_sq s).const_mul (4 * κ)).const_sub u).mul_const a).exp.congr_deriv
    (by ring)

/-- The observables `exp ((u - 4 κ cos² s) a)` and their derivatives in `s` are bounded uniformly in
`s`, and in `a` in a finite family. -/
theorem exists_abs_exp_sub_mul_cos_sq_mul_le {ι : Type*} [Finite ι] (u κ : ℝ) (a : ι → ℝ) :
    ∃ M : ℝ, ∀ s i, |Real.exp ((u - 4 * κ * Real.cos s ^ 2) * a i)| ≤ M ∧
      |8 * κ * Real.sin s * Real.cos s *
        (a i * Real.exp ((u - 4 * κ * Real.cos s ^ 2) * a i))| ≤ M := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun i =>
    (1 + 8 * |κ| * |a i|) * Real.exp ((|u| + 4 * |κ|) * |a i|)).bddAbove
  refine ⟨M, fun s i => ?_⟩
  have hu : |u - 4 * κ * Real.cos s ^ 2| ≤ |u| + 4 * |κ| := by
    refine (abs_sub _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg (sq_nonneg (Real.cos s))]
    exact mul_le_of_le_one_right (by positivity) (Real.cos_sq_le_one s)
  have he : Real.exp ((u - 4 * κ * Real.cos s ^ 2) * a i) ≤
      Real.exp ((|u| + 4 * |κ|) * |a i|) := Real.exp_le_exp.2 <| (le_abs_self _).trans <| by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have hsc : |Real.sin s * Real.cos s| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one s)).trans
      (Real.abs_cos_le_one s)
  have h8 : 0 ≤ 8 * |κ| * |a i| := by positivity
  have hMi := hM ⟨i, rfl⟩
  dsimp only at hMi
  rw [add_mul, one_mul] at hMi
  refine ⟨?_, ?_⟩
  · rw [Real.abs_exp]
    linarith only [he, hMi, mul_nonneg h8 (Real.exp_pos ((|u| + 4 * |κ|) * |a i|)).le]
  · calc _ = 8 * |κ| * |a i| * (|Real.sin s * Real.cos s| *
          Real.exp ((u - 4 * κ * Real.cos s ^ 2) * a i)) := by
          simp only [abs_mul, Real.abs_exp, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
          ring
      _ ≤ 8 * |κ| * |a i| * (1 * Real.exp ((|u| + 4 * |κ|) * |a i|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsc he (Real.exp_pos _).le zero_le_one) h8
      _ ≤ M := by linarith only [hMi, Real.exp_pos ((|u| + 4 * |κ|) * |a i|)]

/-- **Monotonicity of the compensated functional (Talagrand, Corollary 1.4.7).**
Along the trigonometric interpolation `s ↦ cos s · X + sin s · Y + h` between two jointly Gaussian
centred fields with `𝔼 X Y = 0`, suppose the covariance difference is
`𝔼 Y_σ Y_τ - 𝔼 X_σ X_τ = -κ (A σ τ - c)` for a nonnegative symmetric function `A` with constant
diagonal and `κ ≥ 0`.  Then for `u₀ ≥ 4 κ` the functional
`s ↦ 𝔼⟨exp ((u₀ - 4 κ cos² s) A(σ¹, σ²))⟩_s` is nondecreasing on `[0, π/2]`. -/
theorem monotoneOn_compensated_functional
    (hXm : ∀ a, Measurable (X a)) (hYm : ∀ a, Measurable (Y a))
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ a, ∫ ω, X a ω ∂P = 0) (hY : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0) (h : α → ℝ) (A : α → α → ℝ) (κ c a₀ u₀ : ℝ)
    (hcov : ∀ σ τ, ∫ ω, Y σ ω * Y τ ω ∂P - ∫ ω, X σ ω * X τ ω ∂P = -κ * (A σ τ - c))
    (hA0 : ∀ σ τ, 0 ≤ A σ τ) (hAs : ∀ σ τ, A σ τ = A τ σ) (hAd : ∀ σ, A σ σ = a₀)
    (hκ : 0 ≤ κ) (hu₀ : 4 * κ ≤ u₀) :
    MonotoneOn (fun s => ∫ ω, ∫ σ : Fin 2 → α,
        Real.exp ((u₀ - 4 * κ * Real.cos s ^ 2) * A (σ 0) (σ 1))
          ∂(Measure.pi fun _ : Fin 2 =>
            Measure.count.tilted fun a => Real.cos s * X a ω + Real.sin s * Y a ω + h a) ∂P)
      (Set.Icc 0 (Real.pi / 2)) := by
  have hP := hXY.isProbabilityMeasure
  obtain ⟨M, hM⟩ := exists_abs_exp_sub_mul_cos_sq_mul_le u₀ κ
    fun σ : Fin 2 → α => A (σ 0) (σ 1)
  have hg : ∀ (t : ℝ) a, AEMeasurable (fun ω => Real.cos t * X a ω + Real.sin t * Y a ω + h a)
      P := fun t a => ((((hXm a).const_mul _).add ((hYm a).const_mul _)).add_const _).aemeasurable
  have hderiv (t : ℝ) := hasDerivAt_integral_replica_trig_moving (R := Fin 2) hXY hX hY h0
    (fun a b => ∫ ω, Y a ω * Y b ω ∂P - ∫ ω, X a ω * X b ω ∂P) (fun _ _ => rfl) h
    (fun s σ => hasDerivAt_exp_sub_mul_cos_sq_mul u₀ κ (A (σ 0) (σ 1)) s)
    (fun s σ => (hM s σ).1) (fun s σ => (hM s σ).2) t
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (Real.pi / 2))
    (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ => (hderiv t).hasDerivWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le
    (ht.2.le.trans (by linarith [Real.pi_pos]))
  have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩
  have hu0 : 0 ≤ u₀ - 4 * κ * Real.cos t ^ 2 := by nlinarith [Real.cos_sq_le_one t]
  rw [← integral_const_mul, ← integral_add]
  · refine integral_nonneg fun ω => (?_ : (0 : ℝ) ≤ _)
    have hcomb := replica_decoupling_comb_nonneg
      (fun a => Real.cos t * X a ω + Real.sin t * Y a ω + h a) A
      (fun a b => ∫ ω, Y a ω * Y b ω ∂P - ∫ ω, X a ω * X b ω ∂P) κ c a₀
      (u₀ - 4 * κ * Real.cos t ^ 2) hA0 hAs hAd hcov hκ hu0
    simp only [integral_const_mul]
    have := mul_nonneg (mul_nonneg hsin hcos) hcomb
    linarith
  · exact (integrable_integral_pi_count_tilted_det (R := Option (Option (Fin 2))) (hg t)
      _).const_mul _
  · exact integrable_integral_pi_count_tilted_det (R := Fin 2) (hg t) _

end Compensated

section SK

open scoped Real Matrix

/-- **Corollary 1.4.7 along the SK smart path.**  For `0 ≤ t ≤ π / 2` and `lam ≥ 2 β²`, the
expected two-replica Gibbs average of `exp ((lam - 2 β² cos² t) N (R₁,₂ - q)²)` for the smart-path
energy at time `t` (SK field `cos t · X`, cavity field `sin t · Y`) is at most the same average
`𝔼⟨exp (lam N (R₁,₂ - q)²)⟩` in the decoupled model (`t = π / 2`).  In Talagrand's parametrization
this is the monotonicity of `t ↦ ν_t (exp ((λ - 2 t β²) N (R₁,₂ - q)²))`.

The external field enters through an arbitrary deterministic energy `b σ`: the book's constant
field is `b σ = h ∑ᵢ σᵢ`, and a site field `η` (Section 1.4, random external fields) is
`b σ = ∑ᵢ ηᵢ σᵢ`.  Only the two Gaussian fields are interpolated. -/
theorem sk_compensated_path_le_decoupled {N : ℕ} (hN : 0 < N) (β q lam : ℝ)
    (b : (Fin N → ℤˣ) → ℝ) (hq : 0 ≤ q) (hlam : 2 * β ^ 2 ≤ lam) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
    ∫ ω : (FinPairs N → ℝ) × (Fin N → ℝ), ∫ σ : Fin 2 → (Fin N → ℤˣ),
        Real.exp ((N * (lam - 2 * β ^ 2 * Real.cos t ^ 2)) * (((N : ℝ)⁻¹ *
          ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            Real.cos t * ((Real.sqrt N)⁻¹ * β *
              ∑ p : FinPairs N, ω.1 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
            Real.sin t * (β * Real.sqrt q * ∑ i, ω.2 i * ((a i : ℤ) : ℝ)) +
            b a)
        ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ≤
      ∫ z : Fin N → ℝ, ∫ σ : Fin 2 → (Fin N → ℤˣ),
        Real.exp ((N * lam) * (((N : ℝ)⁻¹ *
          ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            β * Real.sqrt q * (∑ i, z i * ((a i : ℤ) : ℝ)) + b a)
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨Pg, hPg⟩ : ∃ Pg : Measure (FinPairs N → ℝ),
      Pg = Measure.pi fun _ : FinPairs N => gaussianReal 0 1 := ⟨_, rfl⟩
  obtain ⟨Pz, hPz⟩ : ∃ Pz : Measure (Fin N → ℝ),
      Pz = Measure.pi fun _ : Fin N => gaussianReal 0 1 := ⟨_, rfl⟩
  have : IsProbabilityMeasure Pg := by rw [hPg]; infer_instance
  have : IsProbabilityMeasure Pz := by rw [hPz]; infer_instance
  obtain ⟨F, G, hF, hG, hFm, hGm, hXG, hX0, hY0, h0, hcov⟩ :=
    exists_sk_smart_path_fields hN β q hq (P := Pg.prod Pz) (by rw [hPg, hPz])
  obtain ⟨r, hr⟩ : ∃ r : (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ, ∀ σ τ,
      r σ τ = (N : ℝ)⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) :=
    ⟨_, fun _ _ => rfl⟩
  have hmono := monotoneOn_compensated_functional (P := Pg.prod Pz)
    (X := fun σ ω => F ω.1 σ) (Y := fun σ ω => G ω.2 σ)
    (fun σ => (measurable_pi_apply σ |>.comp hFm).comp measurable_fst)
    (fun σ => (measurable_pi_apply σ |>.comp hGm).comp measurable_snd) hXG hX0 hY0 h0
    b (fun σ τ => (r σ τ - q) ^ 2) ((N : ℝ) * β ^ 2 / 2)
    (q ^ 2 + (N : ℝ)⁻¹) ((1 - q) ^ 2) ((N : ℝ) * lam)
    (fun σ τ => by simpa only [hr] using hcov σ τ) (fun σ τ => sq_nonneg _)
    (fun σ τ => by simp only [hr, dotProduct_comm (fun i => ((σ i : ℤ) : ℝ))])
    (fun σ => by rw [hr, inv_mul_units_dotProduct_self (by simp) (by positivity)])
    (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left hlam (Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hle := hmono ht (Set.right_mem_Icc.2 (by positivity)) ht.2
  have hL : (N : ℝ) * lam - 4 * ((N : ℝ) * β ^ 2 / 2) * Real.cos t ^ 2 =
      N * (lam - 2 * β ^ 2 * Real.cos t ^ 2) := by ring
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, one_mul, zero_mul, zero_add,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, hL, hF, hG,
    hr] at hle
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (Fin N → ℝ) → ℝ, ∀ z, Ψ z =
      ∫ σ : Fin 2 → (Fin N → ℤˣ),
        Real.exp ((N * lam) * (((N : ℝ)⁻¹ *
          ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            β * Real.sqrt q * (∑ i, z i * ((a i : ℤ) : ℝ)) + b a) :=
    ⟨_, fun _ => rfl⟩
  have e2 := integral_fun_snd (μ := Pg) (ν := Pz) Ψ
  simp only [hΨ, probReal_univ, one_smul] at e2
  rw [e2] at hle
  subst hPg hPz
  exact hle

/-- **Corollary 1.4.7 at the endpoints of the SK smart path.**  For `s ≥ 0`, the Gibbs average
`𝔼⟨exp (s N (R₁,₂ - q)²)⟩` of the SK model with `N` spins is at most the same average
`𝔼⟨exp ((s + 2 β²) N (R₁,₂ - q)²)⟩` in the decoupled (Guerra cavity) model with site disorder
`β √q zᵢ`, for every `q ≥ 0`.  Here `⟨·⟩` is the average over two independent replicas, and the
external field is any deterministic energy `b σ` (for instance `h ∑ᵢ σᵢ` or `∑ᵢ ηᵢ σᵢ`). -/
theorem sk_compensated_le_decoupled {N : ℕ} (hN : 0 < N) (β q s : ℝ)
    (b : (Fin N → ℤˣ) → ℝ) (hq : 0 ≤ q) (hs : 0 ≤ s) :
    ∫ g : FinPairs N → ℝ, ∫ σ : Fin 2 → (Fin N → ℤˣ),
        Real.exp ((N * s) * (((N : ℝ)⁻¹ *
          ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            (Real.sqrt N)⁻¹ * β *
              (∑ p : FinPairs N, g p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
              b a)
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
      ∫ z : Fin N → ℝ, ∫ σ : Fin 2 → (Fin N → ℤˣ),
        Real.exp ((N * (s + 2 * β ^ 2)) * (((N : ℝ)⁻¹ *
          ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            β * Real.sqrt q * (∑ i, z i * ((a i : ℤ) : ℝ)) + b a)
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) := by
  have hle := sk_compensated_path_le_decoupled hN β q (s + 2 * β ^ 2) b hq (by linarith)
    (Set.left_mem_Icc.2 (by positivity))
  simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, one_pow, mul_one,
    add_sub_cancel_right] at hle
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (FinPairs N → ℝ) → ℝ, ∀ g, Ψ g =
      ∫ σ : Fin 2 → (Fin N → ℤˣ),
        Real.exp ((N * s) * (((N : ℝ)⁻¹ *
          ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            (Real.sqrt N)⁻¹ * β *
              (∑ p : FinPairs N, g p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
              b a) := ⟨_, fun _ => rfl⟩
  have e1 := integral_fun_fst (μ := Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
    (ν := Measure.pi fun _ : Fin N => gaussianReal 0 1) Ψ
  simp only [hΨ, probReal_univ, one_smul] at e1
  rw [e1] at hle
  exact hle

end SK

end SpinGlasses
