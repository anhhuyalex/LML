/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityOuterBound
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TrigSquareParam

/-!
# Averaging the conditional cavity derivative

The new-edge/scalar interpolation can be differentiated with the old disorder
held fixed.  This module supplies the one missing analytic step: a uniformly
bounded conditional derivative remains differentiable after averaging any
independent old disorder.  The base energy is deliberately an argument rather
than an SK-specific definition, so this applies to other finite cavity models.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- Average the conditional cavity derivative over arbitrary independent base
disorder.  The sole model-specific inputs are a measurable base energy and the
explicit last-spin fields; no cavity Gibbs-measure wrapper is introduced. -/
theorem hasDerivAt_integral_cavity_outer
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (N n : ℕ) (β q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (B : Ω₀ → (Fin (N + 1) → ℤˣ) → ℝ) (hB : ∀ a, Measurable (fun η => B η a))
    (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) (M : ℝ) (hf : ∀ σ, |f σ| ≤ M) (t : ℝ) :
    HasDerivAt (fun s =>
      ∫ η, ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
            (fun a : Fin (N + 1) → ℤˣ =>
              Real.cos s * ((Real.sqrt (N + 1))⁻¹ * β *
                (a (Fin.last N) : ℝ) * ∑ i : Fin N, ω.1 i * (a i.castSucc : ℝ)) +
              Real.sin s * (β * (a (Fin.last N) : ℝ) * ω.2 * Real.sqrt q) + B η a))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1)) ∂P₀)
      (∫ η, Real.sin t * Real.cos t *
        ∫ ω : (Fin N → ℝ) × ℝ,
          ∫ τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ,
            f (fun r => τ (some (some r))) *
              ((∑ r : Fin n, ∑ r' : Fin n,
                  β ^ 2 * (τ (some (some r)) (Fin.last N) : ℝ) *
                    (τ (some (some r')) (Fin.last N) : ℝ) *
                    (q - (N + 1 : ℝ)⁻¹ *
                      ((fun i : Fin N => (τ (some (some r)) i.castSucc : ℝ)) ⬝ᵥ
                        fun i : Fin N => (τ (some (some r')) i.castSucc : ℝ)))) -
                2 * (n : ℝ) * ∑ r : Fin n,
                  β ^ 2 * (τ (some (some r)) (Fin.last N) : ℝ) *
                    (τ (some none) (Fin.last N) : ℝ) *
                    (q - (N + 1 : ℝ)⁻¹ *
                      ((fun i : Fin N => (τ (some (some r)) i.castSucc : ℝ)) ⬝ᵥ
                        fun i : Fin N => (τ (some none) i.castSucc : ℝ))) -
                (n : ℝ) * (β ^ 2 * (τ (some none) (Fin.last N) : ℝ) *
                  (τ (some none) (Fin.last N) : ℝ) *
                  (q - (N + 1 : ℝ)⁻¹ *
                    ((fun i : Fin N => (τ (some none) i.castSucc : ℝ)) ⬝ᵥ
                      fun i : Fin N => (τ (some none) i.castSucc : ℝ)))) +
                (n : ℝ) * ((n : ℝ) + 1) *
                  (β ^ 2 * (τ (some none) (Fin.last N) : ℝ) *
                    (τ none (Fin.last N) : ℝ) *
                    (q - (N + 1 : ℝ)⁻¹ *
                      ((fun i : Fin N => (τ (some none) i.castSucc : ℝ)) ⬝ᵥ
                        fun i : Fin N => (τ none i.castSucc : ℝ)))))
          ∂(Measure.pi fun _ : Option (Option (Fin n)) => Measure.count.tilted
            (fun a : Fin (N + 1) → ℤˣ =>
              Real.cos t * ((Real.sqrt (N + 1))⁻¹ * β *
                (a (Fin.last N) : ℝ) * ∑ i : Fin N, ω.1 i * (a i.castSucc : ℝ)) +
              Real.sin t * (β * (a (Fin.last N) : ℝ) * ω.2 * Real.sqrt q) + B η a))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1)) ∂P₀) t := by
  have hq0 : 0 ≤ q := hq.1
  let P : Measure ((Fin N → ℝ) × ℝ) :=
    (Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1)
  let E : ℝ → Ω₀ → (Fin N → ℝ) × ℝ → (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
  let U : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := fun a b =>
    β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
      (q - (N + 1 : ℝ)⁻¹ *
        ((fun i : Fin N => (a i.castSucc : ℝ)) ⬝ᵥ fun i : Fin N => (b i.castSucc : ℝ)))
  let C : ℝ := 2 * (n : ℝ) * (2 * (n : ℝ) + 1) * (2 * β ^ 2)
  let F : ℝ → Ω₀ → ℝ := fun s η =>
    ∫ ω : (Fin N → ℝ) × ℝ,
      ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (E s η ω)) ∂P
  let D : ℝ → Ω₀ → ℝ := fun s η => Real.sin s * Real.cos s *
    ∫ ω : (Fin N → ℝ) × ℝ,
      ∫ τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ,
        f (fun r => τ (some (some r))) *
          ((∑ r : Fin n, ∑ r' : Fin n,
              U (τ (some (some r))) (τ (some (some r')))) -
            2 * (n : ℝ) * ∑ r : Fin n, U (τ (some (some r))) (τ (some none)) -
            (n : ℝ) * U (τ (some none)) (τ (some none)) +
            (n : ℝ) * ((n : ℝ) + 1) * U (τ (some none)) (τ none))
        ∂(Measure.pi fun _ : Option (Option (Fin n)) =>
          Measure.count.tilted (E s η ω)) ∂P
  have hEm (s : ℝ) (a : Fin (N + 1) → ℤˣ) :
      Measurable (fun x : Ω₀ × ((Fin N → ℝ) × ℝ) => E s x.1 x.2 a) := by
    dsimp [E]
    fun_prop
  have hFm : ∀ s, AEStronglyMeasurable (F s) P₀ := by
    intro s
    have hm : Measurable (fun x : Ω₀ × ((Fin N → ℝ) × ℝ) =>
        ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (E s x.1 x.2))) :=
      measurable_integral_pi_count_tilted (hEm s) fun _ => measurable_const
    exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hDm : AEStronglyMeasurable (D t) P₀ := by
    have hm : Measurable (fun x : Ω₀ × ((Fin N → ℝ) × ℝ) =>
        ∫ τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ,
          f (fun r => τ (some (some r))) *
            ((∑ r : Fin n, ∑ r' : Fin n,
                U (τ (some (some r))) (τ (some (some r')))) -
              2 * (n : ℝ) * ∑ r : Fin n, U (τ (some (some r))) (τ (some none)) -
              (n : ℝ) * U (τ (some none)) (τ (some none)) +
              (n : ℝ) * ((n : ℝ) + 1) * U (τ (some none)) (τ none))
          ∂(Measure.pi fun _ : Option (Option (Fin n)) =>
            Measure.count.tilted (E t x.1 x.2))) :=
      measurable_integral_pi_count_tilted (hEm t) fun _ => measurable_const
    refine (stronglyMeasurable_const.mul ?_).aestronglyMeasurable
    exact hm.stronglyMeasurable.integral_prod_right'
  have hFi : Integrable (F t) P₀ := by
    refine Integrable.of_bound (hFm t) M (ae_of_all _ fun η => ?_)
    rw [Real.norm_eq_abs]
    dsimp [F]
    simpa only [Real.norm_eq_abs, P, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := P) (f := fun ω =>
      ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (E t η ω)))
      (C := M) (ae_of_all _ fun ω => by
        simpa only [Real.norm_eq_abs] using abs_integral_pi_count_tilted_le _ hf)
  have hderiv : ∀ η s, HasDerivAt (fun u => F u η) (D s η) s := by
    intro η s
    simpa only [F, D, E, U, P, Fintype.card_fin] using
      hasDerivAt_integral_cavity_conditional N n β q hq0 (B η) f s
  have hbound : ∀ η s, |D s η| ≤ M * C := by
    intro η s
    simpa only [D, E, U, C, P] using
      abs_cavity_conditional_derivative_le N n β q hq (B η) f M hf s
  simpa only [F, D, E, U, P] using
    hasDerivAt_integral_of_norm_deriv_le_const (μ := P₀) (x₀ := t) (M * C) hFm hFi hDm
      (ae_of_all _ fun η s => hbound η s) (ae_of_all _ fun η s => hderiv η s)

/-- The old-pair-disorder specialization of the averaged cavity derivative.
It is the angle form of the analytic part of Talagrand's Lemma 1.6.3; the
next algebraic step cancels its constant diagonal and rewrites the ordered
off-diagonal sum. -/
theorem hasDerivAt_integral_sk_cavity_path_angle (N n : ℕ) (β q h : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) (t : ℝ) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    HasDerivAt (fun s =>
      ∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
            (fun a : Fin (N + 1) → ℤˣ =>
              Real.cos s * ((Real.sqrt (N + 1))⁻¹ * β *
                (a (Fin.last N) : ℝ) * ∑ i : Fin N, ω.1 i * (a i.castSucc : ℝ)) +
              Real.sin s * (β * (a (Fin.last N) : ℝ) * ω.2 * Real.sqrt q) + B g' a))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
      (∫ g', Real.sin t * Real.cos t *
        ∫ ω : (Fin N → ℝ) × ℝ,
          ∫ τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ,
            f (fun r => τ (some (some r))) *
              ((∑ r : Fin n, ∑ r' : Fin n,
                  β ^ 2 * (τ (some (some r)) (Fin.last N) : ℝ) *
                    (τ (some (some r')) (Fin.last N) : ℝ) *
                    (q - (N + 1 : ℝ)⁻¹ *
                      ((fun i : Fin N => (τ (some (some r)) i.castSucc : ℝ)) ⬝ᵥ
                        fun i : Fin N => (τ (some (some r')) i.castSucc : ℝ)))) -
                2 * (n : ℝ) * ∑ r : Fin n,
                  β ^ 2 * (τ (some (some r)) (Fin.last N) : ℝ) *
                    (τ (some none) (Fin.last N) : ℝ) *
                    (q - (N + 1 : ℝ)⁻¹ *
                      ((fun i : Fin N => (τ (some (some r)) i.castSucc : ℝ)) ⬝ᵥ
                        fun i : Fin N => (τ (some none) i.castSucc : ℝ))) -
                (n : ℝ) * (β ^ 2 * (τ (some none) (Fin.last N) : ℝ) *
                  (τ (some none) (Fin.last N) : ℝ) *
                  (q - (N + 1 : ℝ)⁻¹ *
                    ((fun i : Fin N => (τ (some none) i.castSucc : ℝ)) ⬝ᵥ
                      fun i : Fin N => (τ (some none) i.castSucc : ℝ)))) +
                (n : ℝ) * ((n : ℝ) + 1) *
                  (β ^ 2 * (τ (some none) (Fin.last N) : ℝ) *
                    (τ none (Fin.last N) : ℝ) *
                    (q - (N + 1 : ℝ)⁻¹ *
                      ((fun i : Fin N => (τ (some none) i.castSucc : ℝ)) ⬝ᵥ
                        fun i : Fin N => (τ none i.castSucc : ℝ)))))
          ∂(Measure.pi fun _ : Option (Option (Fin n)) => Measure.count.tilted
            (fun a : Fin (N + 1) → ℤˣ =>
              Real.cos t * ((Real.sqrt (N + 1))⁻¹ * β *
                (a (Fin.last N) : ℝ) * ∑ i : Fin N, ω.1 i * (a i.castSucc : ℝ)) +
              Real.sin t * (β * (a (Fin.last N) : ℝ) * ω.2 * Real.sqrt q) + B g' a))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) t := by
  dsimp
  obtain ⟨M, hM⟩ : ∃ M, ∀ σ, |f σ| ≤ M :=
    (Set.finite_range fun σ => |f σ|).bddAbove.imp fun M hM σ => hM ⟨σ, rfl⟩
  apply hasDerivAt_integral_cavity_outer
  · exact hq
  · intro a
    fun_prop
  · exact hM

/-- The old-disorder cavity derivative with the diagonal removed and the
remaining symmetric replica pairs indexed only once. This is the clean angle
form preceding Talagrand's change from the angle to `t = cos² s`. -/
theorem hasDerivAt_integral_sk_cavity_path_angle_offDiag (N n : ℕ) (β q h : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) (t : ℝ) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    let U : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := fun a b =>
      β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
        (q - (N + 1 : ℝ)⁻¹ *
          ((fun i : Fin N => (a i.castSucc : ℝ)) ⬝ᵥ fun i : Fin N =>
            (b i.castSucc : ℝ)))
    HasDerivAt (fun s =>
      ∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (E s g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
      (Real.sin t * Real.cos t * ∫ g',
        ∫ ω : (Fin N → ℝ) × ℝ,
          ∫ τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ,
            f (fun r => τ (some (some r))) *
              (2 * ∑ p : Fin n × Fin n with p.1 < p.2,
                  U (τ (some (some p.1))) (τ (some (some p.2))) -
                2 * (n : ℝ) * ∑ r : Fin n,
                  U (τ (some (some r))) (τ (some none)) +
                (n : ℝ) * ((n : ℝ) + 1) * U (τ (some none)) (τ none))
          ∂(Measure.pi fun _ : Option (Option (Fin n)) =>
            Measure.count.tilted (E t g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) t := by
  dsimp
  refine (hasDerivAt_integral_sk_cavity_path_angle N n β q h hq f t).congr_deriv ?_
  rw [integral_const_mul]
  apply congrArg (fun x : ℝ => Real.sin t * Real.cos t * x)
  refine integral_congr_ae (ae_of_all _ fun g' => ?_)
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  apply congrArg (fun x : ℝ => f (fun r => τ (some (some r))) * x)
  simpa only [Fintype.card_fin] using
    (replica_covariance_combination_eq_two_sum_lt _ _
      (fun a => sk_cavity_covariance_diagonal N β q a)
      (fun a b => sk_cavity_covariance_symmetric N β q a b) τ)

/-- **Talagrand's Eq. (1.151).** Reparameterize the clean cavity angle path by
`t = cos² s` on the open unit interval. The chain-rule factor `-1 / 2` is pushed under
the three integrals, which reverses the covariance kernel `q - R⁻` to the book's
`R⁻ - q`. The replicas `1, …, n` are `some (some r)`, and the two extra replicas
`n + 1` and `n + 2` are `some none` and `none`. -/
theorem hasDerivAt_integral_sk_cavity_path_square (N n : ℕ) (β q h t : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    let K : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityKernel% N β q)
    HasDerivAt (fun u =>
      ∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
            (E (Real.arccos (Real.sqrt u)) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
      (∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ,
          f (fun r => τ (some (some r))) *
            ((∑ p : Fin n × Fin n with p.1 < p.2,
                K (τ (some (some p.1))) (τ (some (some p.2)))) -
              (n : ℝ) * ∑ r : Fin n, K (τ (some (some r))) (τ (some none)) +
              (n : ℝ) * ((n : ℝ) + 1) / 2 * K (τ (some none)) (τ none))
        ∂(Measure.pi fun _ : Option (Option (Fin n)) => Measure.count.tilted
          (E (Real.arccos (Real.sqrt t)) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) t := by
  dsimp
  refine (HasDerivAt.comp_arccos_sqrt_of_sin_cos ht.1 ht.2
    (hasDerivAt_integral_sk_cavity_path_angle_offDiag N n β q h hq f
      (Real.arccos (Real.sqrt t)))).congr_deriv ?_
  simp only [neg_div, ← integral_div, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun g' => ?_)
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  have hneg := neg_half_replica_covariance_offDiag (R := Fin n)
    (fun a b : Fin (N + 1) → ℤˣ => β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
      (q - (N + 1 : ℝ)⁻¹ *
        ((fun i : Fin N => (a i.castSucc : ℝ)) ⬝ᵥ fun i : Fin N => (b i.castSucc : ℝ))))
    (fun r => τ r)
  simp only [Fintype.card_fin, neg_sk_cavity_covariance] at hneg
  dsimp only
  rw [← hneg]
  ring

/-- **Talagrand's Eq. (1.152).** The same derivative with the full overlap `R` in place of the
truncated overlap `R⁻`: the kernel changes by the constant `β² / (N + 1)`, which cancels because
the three replica families have total weight zero. -/
theorem hasDerivAt_integral_sk_cavity_path_square_full (N n : ℕ) (β q h t : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    let K : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := fun a b =>
      β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
        ((N + 1 : ℝ)⁻¹ *
          ((fun i : Fin (N + 1) => (a i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) =>
            (b i : ℝ)) - q)
    HasDerivAt (fun u =>
      ∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted
            (E (Real.arccos (Real.sqrt u)) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
      (∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ,
          f (fun r => τ (some (some r))) *
            ((∑ p : Fin n × Fin n with p.1 < p.2,
                K (τ (some (some p.1))) (τ (some (some p.2)))) -
              (n : ℝ) * ∑ r : Fin n, K (τ (some (some r))) (τ (some none)) +
              (n : ℝ) * ((n : ℝ) + 1) / 2 * K (τ (some none)) (τ none))
        ∂(Measure.pi fun _ : Option (Option (Fin n)) => Measure.count.tilted
          (E (Real.arccos (Real.sqrt t)) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) t := by
  intro B E K
  refine (hasDerivAt_integral_sk_cavity_path_square N n β q h t hq ht f).congr_deriv ?_
  refine integral_congr_ae (ae_of_all _ fun g' => ?_)
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  beta_reduce
  congr 1
  simp only [K, sk_cavity_kernel_full_eq]
  have h := replicaPairCombination_add_const n
    (fun a b : Fin (N + 1) → ℤˣ => β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
      ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (a i.castSucc : ℝ)) ⬝ᵥ fun i : Fin N =>
        (b i.castSucc : ℝ)) - q)) (β ^ 2 / (N + 1 : ℝ)) τ
  rw [MeasureTheory.replicaPairCombination_fin, MeasureTheory.replicaPairCombination_fin] at h
  exact h.symm

/-- The weighted replica-pair sum for two observed replicas expands into four kernel terms:
weights `1, -2, -2, +3` on `K 01`, `K 0∗`, `K 1∗`, `K ∗∗`. -/
theorem replica_pair_sum_two_eq_four_terms {A : Type*} (K : A → A → ℝ)
    (τ : Option (Option (Fin 2)) → A) :
    (∑ p : Fin 2 × Fin 2 with p.1 < p.2, K (τ (some (some p.1))) (τ (some (some p.2)))) -
        ((2 : ℕ) : ℝ) * ∑ r : Fin 2, K (τ (some (some r))) (τ (some none)) +
        ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1) / 2 * K (τ (some none)) (τ none) =
      K (τ (some (some 0))) (τ (some (some 1))) - 2 * K (τ (some (some 0))) (τ (some none)) -
        2 * K (τ (some (some 1))) (τ (some none)) + 3 * K (τ (some none)) (τ none) := by
  have hp : (Finset.univ.filter fun p : Fin 2 × Fin 2 => p.1 < p.2) =
      {((0 : Fin 2), (1 : Fin 2))} := by decide
  rw [hp, Finset.sum_singleton, Fin.sum_univ_two]
  push_cast
  ring

/-- **Talagrand's Eq. (1.152) for two replicas** (the four-replica form): the derivative of
`ν_t(f)` for `f` a function of `σ¹, σ²` has the weights `1, -2, -2, +3` on the kernels
`K(σ¹,σ²)`, `K(σ¹,σ³)`, `K(σ²,σ³)`, `K(σ³,σ⁴)`, where `σ³, σ⁴` are the two extra replicas.
This is `hasDerivAt_integral_sk_cavity_path_square_full` at `n = 2`, with the families written
out. -/
theorem hasDerivAt_integral_sk_cavity_path_square_full_two (N : ℕ) (β q h t : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (f : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    let K : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := fun a b =>
      β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
        ((N + 1 : ℝ)⁻¹ *
          ((fun i : Fin (N + 1) => (a i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) =>
            (b i : ℝ)) - q)
    HasDerivAt (fun u =>
      ∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, f σ
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted
            (E (Real.arccos (Real.sqrt u)) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
      (∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ τ : Option (Option (Fin 2)) → Fin (N + 1) → ℤˣ,
          f (fun r => τ (some (some r))) *
            (K (τ (some (some 0))) (τ (some (some 1))) -
              2 * K (τ (some (some 0))) (τ (some none)) -
              2 * K (τ (some (some 1))) (τ (some none)) +
              3 * K (τ (some none)) (τ none))
        ∂(Measure.pi fun _ : Option (Option (Fin 2)) => Measure.count.tilted
          (E (Real.arccos (Real.sqrt t)) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) t := by
  intro B E K
  refine (hasDerivAt_integral_sk_cavity_path_square_full N 2 β q h t hq ht f).congr_deriv ?_
  refine integral_congr_ae (ae_of_all _ fun g' => ?_)
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  beta_reduce
  congr 1
  exact replica_pair_sum_two_eq_four_terms K τ

end SpinGlasses
