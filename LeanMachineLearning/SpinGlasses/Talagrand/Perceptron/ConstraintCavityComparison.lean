/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CavityRotation
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityEndpoint
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityCovariance

/-!
# Lemma 2.3.4 and Proposition 2.3.5: decoupling the last constraint

Talagrand Section 2.3. Lemma 2.3.4 (2.61): for a nonnegative observable `f` of `n` replicas of the
spins, the average under the interpolating system at any angle `s₁` is at most `exp (4 n D)` times
the average at any other angle `s₂`, where `|u| ≤ D`: the two energies differ only by
`u (S_{s₁}) - u (S_{s₂})`, bounded by `2 D`. This is a pointwise comparison of Gibbs weights, so no
derivative estimate is needed.

Proposition 2.3.5 (2.62): the average of `f u'(S^{r₁}) u'(S^{r₂})`, where `S` is the field of the
last constraint, is `r̂` times the average of `f`, up to the overlap error. The last constraint is a
new term in the energy of the system of the other constraints, and
`ForMathlib/Probability/Gibbs/Gaussian/CavityRotation.lean` decouples such a term. The same general
form serves the interpolating constraint of Section 2.4 (`InterpolatingCavityBound.lean`).

## Main declarations

* `SpinGlasses.integral_pi_tilted_cavityPath_le_exp_mul`: Lemma 2.3.4.
* `SpinGlasses.integral_integral_smartPath_succ_eq_cavity_field`: the average with `M + 1`
  constraints is the average with `M` constraints and one new field.
* `SpinGlasses.exists_abs_integral_deriv_mul_deriv_sub_rhat_mul_le`: Proposition 2.3.5 for any old
  system and any new field of variance one, and `…_holder` for bounded observables with conjugate
  exponents.
* `SpinGlasses.abs_integral_smartPath_deriv_mul_sub_rhat_le_holder`, `…_first_moment` and
  `…_of_ae_abs_le`: Proposition 2.3.5 with conjugate exponents and at the two endpoints.

**Convention.** As throughout Section 2.3, the cavity step goes from `M` old constraints to
`M + 1` constraints on `N + 1` spins (`PerceptronSpin N`); downstream Section 2.4/2.5 results at
total constraint count `M` shift `M` by `1` when instantiating these lemmas.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

universe uR uΩ uα uL uK₁ uK₂

namespace SpinGlasses

section Comparison

variable {N M : ℕ} {u : ℝ → ℝ} {D : ℝ}

/-- **Lemma 2.3.4, Eq. (2.61), integrated over the disorder.** For a probability law `P` of the
disorder `ω` and the common Gaussian `z`, and a bounded nonnegative observable `F ω z f` of the
spins of `R` replicas (which may depend on the disorder and on `z`), the disorder average at angle
`s₁` of the replica Gibbs average is at most `exp (4 |R| D)` times the one at angle `s₂`. -/
theorem integral_integral_pi_tilted_cavityPath_le_exp_mul (hu : Measurable u)
    (hD : ∀ x, |u x| ≤ D) (t q s₁ s₂ : ℝ)
    {P : Measure (SmartPathDisorder N (M + 1) × ℝ)} [IsProbabilityMeasure P]
    {R : Type*} [Fintype R]
    {F : SmartPathDisorder N (M + 1) × ℝ → (R → PerceptronSpin N) → ℝ}
    (hF : Measurable fun p : (SmartPathDisorder N (M + 1) × ℝ) × (R → PerceptronSpin N) =>
      F p.1 p.2) {K : ℝ} (hF0 : ∀ p f, 0 ≤ F p f) (hFb : ∀ p f, F p f ≤ K) :
    ∫ p, ∫ σ : R → SmartPathState N (M + 1) × ℝ, F p (fun r => (σ r).1.1)
      ∂(Measure.pi fun _ : R => ((smartPathBase N (M + 1)).prod (gaussianReal 0 1)).tilted
        fun x : SmartPathState N (M + 1) × ℝ =>
          smartPathEnergy u t ((Fin.init p.1.1.1, Fin.init p.1.1.2), p.1.2)
            (x.1.1, Fin.init x.1.2) +
            u (Real.cos s₁ * smartPathField t p.1 x.1 (Fin.last M) +
              Real.sin s₁ * (Real.sqrt q * p.2 + Real.sqrt (1 - q) * x.2))) ∂P ≤
      Real.exp (4 * Fintype.card R * D) *
      ∫ p, ∫ σ : R → SmartPathState N (M + 1) × ℝ, F p (fun r => (σ r).1.1)
        ∂(Measure.pi fun _ : R => ((smartPathBase N (M + 1)).prod (gaussianReal 0 1)).tilted
          fun x : SmartPathState N (M + 1) × ℝ =>
            smartPathEnergy u t ((Fin.init p.1.1.1, Fin.init p.1.1.2), p.1.2)
              (x.1.1, Fin.init x.1.2) +
              u (Real.cos s₂ * smartPathField t p.1 x.1 (Fin.last M) +
                Real.sin s₂ * (Real.sqrt q * p.2 + Real.sqrt (1 - q) * x.2))) ∂P := by
  have hD' : ∀ x, u x ≤ D := fun x => le_of_abs_le (hD x)
  have hE : ∀ s : ℝ, Measurable fun r : (SmartPathDisorder N (M + 1) × ℝ) ×
      (SmartPathState N (M + 1) × ℝ) =>
      smartPathEnergy u t ((Fin.init r.1.1.1.1, Fin.init r.1.1.1.2), r.1.1.2)
        (r.2.1.1, Fin.init r.2.1.2) +
        u (Real.cos s * smartPathField t r.1.1 r.2.1 (Fin.last M) +
          Real.sin s * (Real.sqrt q * r.1.2 + Real.sqrt (1 - q) * r.2.2)) := fun s => by
    have hr : Measurable fun r : (SmartPathDisorder N (M + 1) × ℝ) ×
        (SmartPathState N (M + 1) × ℝ) =>
        ((r.1.1, r.2.1) : SmartPathDisorder N (M + 1) × SmartPathState N (M + 1)) :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
    have h1 := (measurable_smartPathEnergy_init_joint (N := N) (M := M) hu t).comp hr
    have h2 := (measurable_smartPathField (N := N) (M := M + 1) t (Fin.last M)).comp hr
    exact h1.add (hu.comp ((measurable_const.mul h2).add (measurable_const.mul (by fun_prop))))
  have hB : ∀ (s : ℝ) (p : SmartPathDisorder N (M + 1) × ℝ) (x : SmartPathState N (M + 1) × ℝ),
      smartPathEnergy u t ((Fin.init p.1.1.1, Fin.init p.1.1.2), p.1.2) (x.1.1, Fin.init x.1.2) +
        u (Real.cos s * smartPathField t p.1 x.1 (Fin.last M) +
          Real.sin s * (Real.sqrt q * p.2 + Real.sqrt (1 - q) * x.2)) ≤
      (M * D + Real.sqrt (1 - t) * |p.1.2|) + D := fun s p x =>
    add_le_add (smartPathEnergy_init_le hD' t p.1 x.1) (hD' _)
  have hG : Measurable fun r : (SmartPathDisorder N (M + 1) × ℝ) ×
      (R → SmartPathState N (M + 1) × ℝ) => F r.1 (fun i => (r.2 i).1.1) :=
    hF.comp (by fun_prop : Measurable fun r : (SmartPathDisorder N (M + 1) × ℝ) ×
      (R → SmartPathState N (M + 1) × ℝ) => (r.1, fun i => (r.2 i).1.1))
  have key := integral_integral_pi_tilted_le_exp_mul_of_abs_sub_le (ι := R)
    (μ := (smartPathBase N (M + 1)).prod (gaussianReal 0 1)) (P := P)
    (E₁ := fun p x => smartPathEnergy u t ((Fin.init p.1.1.1, Fin.init p.1.1.2), p.1.2)
        (x.1.1, Fin.init x.1.2) +
        u (Real.cos s₁ * smartPathField t p.1 x.1 (Fin.last M) +
          Real.sin s₁ * (Real.sqrt q * p.2 + Real.sqrt (1 - q) * x.2)))
    (E₀ := fun p x => smartPathEnergy u t ((Fin.init p.1.1.1, Fin.init p.1.1.2), p.1.2)
        (x.1.1, Fin.init x.1.2) +
        u (Real.cos s₂ * smartPathField t p.1 x.1 (Fin.last M) +
          Real.sin s₂ * (Real.sqrt q * p.2 + Real.sqrt (1 - q) * x.2)))
    (hE s₂) (hE s₁) (B := fun p => (M * D + Real.sqrt (1 - t) * |p.1.2|) + D)
    (hB s₂) (C := 2 * D) (fun p x => by
      rw [add_sub_add_left_eq_sub]
      exact (abs_sub _ _).trans ((add_le_add (hD _) (hD _)).trans_eq (two_mul D).symm))
    (G := fun p σ => F p (fun i => (σ i).1.1)) hG (M := K) (fun p σ => hF0 _ _) (fun p σ => hFb _ _)
  have e : 2 * (Fintype.card R : ℝ) * (2 * D) = 4 * Fintype.card R * D := by ring
  rw [e] at key
  exact key

/-- **Lemma 2.3.4, Eq. (2.61).** For `f ≥ 0` a function of the spins of `R` replicas, the replica
average at angle `s₁` is at most `exp (4 |R| D)` times the one at angle `s₂`. -/
theorem integral_pi_tilted_cavityPath_le_exp_mul (hu : Measurable u) (hD : ∀ x, |u x| ≤ D)
    (t q z s₁ s₂ : ℝ) (ω : SmartPathDisorder N (M + 1)) {R : Type*} [Fintype R]
    (f : (R → PerceptronSpin N) → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) :
    ∫ σ : R → SmartPathState N (M + 1) × ℝ, f (fun r => (σ r).1.1)
      ∂(Measure.pi fun _ : R => ((smartPathBase N (M + 1)).prod (gaussianReal 0 1)).tilted
        fun p : SmartPathState N (M + 1) × ℝ =>
          smartPathEnergy u t ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2) (p.1.1, Fin.init p.1.2) +
            u (Real.cos s₁ * smartPathField t ω p.1 (Fin.last M) +
              Real.sin s₁ * (Real.sqrt q * z + Real.sqrt (1 - q) * p.2))) ≤
      Real.exp (4 * Fintype.card R * D) *
      ∫ σ : R → SmartPathState N (M + 1) × ℝ, f (fun r => (σ r).1.1)
        ∂(Measure.pi fun _ : R => ((smartPathBase N (M + 1)).prod (gaussianReal 0 1)).tilted
          fun p : SmartPathState N (M + 1) × ℝ =>
            smartPathEnergy u t ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2) (p.1.1, Fin.init p.1.2) +
              u (Real.cos s₂ * smartPathField t ω p.1 (Fin.last M) +
                Real.sin s₂ * (Real.sqrt q * z + Real.sqrt (1 - q) * p.2))) := by
  classical
  have key := integral_integral_pi_tilted_cavityPath_le_exp_mul (N := N) (M := M) hu hD t q s₁ s₂
    (P := Measure.dirac (ω, z)) (R := R) (F := fun _ g => f g) (K := ∑ σ, f σ)
    ((measurable_of_finite f).comp measurable_snd) (fun _ g => hf0 g)
    (fun _ g => Finset.single_le_sum (f := f) (fun σ _ => hf0 σ) (Finset.mem_univ g))
  simpa only [integral_dirac] using key

end Comparison

/-- The standard Gaussian law of a vector with the index set `K`. -/
local notation "γ[" K "]" => Measure.pi fun _ : K => gaussianReal 0 1

/-- **The last constraint as a new field.** The average over the disorder and the replicas of the
smart path with `M + 1` constraints, of a function of the first `M` constraints and of the last
field, is the average for the smart path with `M` constraints to which the term `u (S)` is added in
the energy, where `S = cavityCoef N t σ ⬝ᵥ w + √((1 - t) / (N + 1)) ξ` with independent standard
Gaussian vectors `w` (shared by the replicas) and `ξ` (not shared). -/
theorem integral_integral_smartPath_succ_eq_cavity_field {N M : ℕ} {R : Type*} [Fintype R]
    {u : ℝ → ℝ} (hu : Measurable u) {D : ℝ} (hD : ∀ x, u x ≤ D) (t : ℝ) (variance : ℝ≥0)
    {Ψ : SmartPathDisorder N M → (R → SmartPathState N M) → (R → ℝ) → ℝ}
    (hΨ : Measurable fun p : SmartPathDisorder N M × (R → SmartPathState N M) × (R → ℝ) =>
      Ψ p.1 p.2.1 p.2.2) :
    ∫ ω, ∫ a : R → SmartPathState N (M + 1), Ψ ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2)
        (fun r => ((a r).1, Fin.init (a r).2)) (fun r => smartPathField t ω (a r) (Fin.last M))
        ∂(Measure.pi fun _ : R => (smartPathBase N (M + 1)).tilted (smartPathEnergy u t ω))
        ∂(smartPathDisorder (Measure.pi fun _ : Fin (M + 1) => γ[Fin N]) variance) =
      ∫ p : SmartPathDisorder N M × (Fin N ⊕ Unit → ℝ), ∫ a : R → SmartPathState N M × (Unit → ℝ),
        Ψ p.1 (fun r => (a r).1) (fun r => cavityCoef N t (a r).1.1 ⬝ᵥ p.2 +
          (fun _ => Real.sqrt ((1 - t) / (N + 1))) ⬝ᵥ (a r).2)
        ∂(Measure.pi fun _ : R => (((smartPathBase N M).tilted (smartPathEnergy u t p.1)).prod
          γ[Unit]).tilted fun x => u (cavityCoef N t x.1.1 ⬝ᵥ p.2 +
            (fun _ => Real.sqrt ((1 - t) / (N + 1))) ⬝ᵥ x.2))
        ∂((smartPathDisorder (Measure.pi fun _ : Fin M => γ[Fin N]) variance).prod
          γ[Fin N ⊕ Unit]) := by
  have hS := measurable_dotProduct_label_add_dotProduct_label (K_aux := Unit)
    (measurable_fst : Measurable (Prod.fst : SmartPathState N M → PerceptronSpin N))
    (cavityCoef N t) fun _ _ => Real.sqrt ((1 - t) / (N + 1))
  have hφ := ((MeasurePreserving.id (smartPathBase N M)).prod (measurePreserving_funUnique
    (gaussianReal 0 1) Unit).symm).comp (measurePreserving_smartPathStateSplit N M)
  refine Eq.trans ?_ (integral_integral_pi_tilted_eq_of_split _ _ (smartPathBase N M) γ[Unit]
    (measurable_smartPathEnergy hu t)
    (fun ω => integrable_exp_perceptron_smart_path_energy hu hD ω t)
    (measurePreserving_smartPathDisorder_lastSplit N M variance) hφ
    (V := fun w x => u (cavityCoef N t x.1.1 ⬝ᵥ w +
      (fun _ => Real.sqrt ((1 - t) / (N + 1))) ⬝ᵥ x.2)) (hu.comp hS)
    (E' := smartPathEnergy u t) (fun ω x => ?_)
    (G := fun p a => Ψ p.1 (fun r => (a r).1) (fun r => cavityCoef N t (a r).1.1 ⬝ᵥ p.2 +
      (fun _ => Real.sqrt ((1 - t) / (N + 1))) ⬝ᵥ (a r).2))
    (hΨ.comp ((measurable_fst.comp measurable_fst).prodMk (Measurable.prodMk (by fun_prop)
      (Measurable.of_eval fun r => hS.comp (by fun_prop : Measurable fun p :
        (SmartPathDisorder N M × (Fin N ⊕ Unit → ℝ)) × (R → SmartPathState N M × (Unit → ℝ)) =>
          (p.1.2, p.2 r)))))))
  · simp [smartPathStateSplit_apply, smartPathField_last_eq_dotProduct, dotProduct]
  · simp [smartPathStateSplit_apply, smartPathField_last_eq_dotProduct, dotProduct,
      smartPathEnergy_eq_init_add]

/-- **Proposition 2.3.5 (2.62), general form.** An old system with the Gibbs laws `μ.tilted (E ω)`
receives the term `u (S)` in its energy, where `S = X (π a) ⬝ᵥ w + b ⬝ᵥ ξ` has the variance one.
The function `d` controls the distance of the covariances from `q` up to `ε`, and `m` bounds the
new averages of `|f| d` for all pairs of the replicas of `f` and two fresh ones. The constant only
depends on the number of replicas and on the bound of `u` and its first three derivatives. -/
theorem exists_abs_integral_deriv_mul_deriv_sub_rhat_mul_le (R : Type uR) [Fintype R] (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type uΩ} {α : Type uα} {L : Type uL} {K₁ : Type uK₁} {K₂ : Type uK₂}
      [MeasurableSpace Ω] [MeasurableSpace α] [Finite L] [MeasurableSpace L]
      [MeasurableSingletonClass L] [Fintype K₁] [Fintype K₂]
      (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ]
      {E : Ω → α → ℝ}, (Measurable fun p : Ω × α => E p.1 p.2) →
      (∀ ω, Integrable (fun a => Real.exp (E ω a)) μ) →
      ∀ {π : α → L}, Measurable π → ∀ (X : L → K₁ → ℝ) (b : K₂ → ℝ) {q : ℝ},
      q ∈ Set.Icc (0 : ℝ) 1 → (∀ l, X l ⬝ᵥ X l + b ⬝ᵥ b = 1) → ∀ {u : ℝ → ℝ},
      (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
      ∀ {f : Ω → (R → α) → ℝ}, (Measurable fun p : Ω × (R → α) => f p.1 p.2) →
      (∀ᵐ ω ∂P, Integrable (f ω) (Measure.pi fun _ : R => μ.tilted (E ω))) →
      Integrable (fun ω => ∫ a, |f ω a| ∂(Measure.pi fun _ : R => μ.tilted (E ω))) P →
      ∀ {d : L → L → ℝ} {ε m : ℝ}, (∀ l l', 0 ≤ d l l') →
      (∀ l l', |q - X l ⬝ᵥ X l'| ≤ d l l' + ε) → ∀ {r₁ r₂ : R}, r₁ ≠ r₂ →
      (∀ i j : Option (Option R), i ≠ j →
        ∫ p : Ω × (K₁ → ℝ), ∫ a : Option (Option R) → α × (K₂ → ℝ),
          |f p.1 (fun r => (a (some (some r))).1)| * d (π (a i).1) (π (a j).1)
            ∂(Measure.pi fun _ : Option (Option R) => ((μ.tilted (E p.1)).prod γ[K₂]).tilted
              fun x => u (X (π x.1) ⬝ᵥ p.2 + b ⬝ᵥ x.2)) ∂(P.prod γ[K₁]) ≤ m) →
      |(∫ p : Ω × (K₁ → ℝ), ∫ a : R → α × (K₂ → ℝ), f p.1 (fun r => (a r).1) *
          (deriv u (X (π (a r₁).1) ⬝ᵥ p.2 + b ⬝ᵥ (a r₁).2) *
            deriv u (X (π (a r₂).1) ⬝ᵥ p.2 + b ⬝ᵥ (a r₂).2))
          ∂(Measure.pi fun _ : R => ((μ.tilted (E p.1)).prod γ[K₂]).tilted
            fun x => u (X (π x.1) ⬝ᵥ p.2 + b ⬝ᵥ x.2)) ∂(P.prod γ[K₁])) -
        perceptronRhat u q * ∫ p : Ω × (K₁ → ℝ), ∫ a : R → α × (K₂ → ℝ),
          f p.1 (fun r => (a r).1) ∂(Measure.pi fun _ : R => ((μ.tilted (E p.1)).prod
            γ[K₂]).tilted fun x => u (X (π x.1) ⬝ᵥ p.2 + b ⬝ᵥ x.2)) ∂(P.prod γ[K₁])| ≤
      C * (m + ε * ∫ p : Ω × (K₁ → ℝ), ∫ a : R → α × (K₂ → ℝ), |f p.1 fun r => (a r).1|
        ∂(Measure.pi fun _ : R => ((μ.tilted (E p.1)).prod γ[K₂]).tilted
          fun x => u (X (π x.1) ⬝ᵥ p.2 + b ⬝ᵥ x.2)) ∂(P.prod γ[K₁])) := by
  refine ⟨(1 + |D| ^ 2) * (((Fintype.card R : ℝ) + 1) * (Fintype.card R + 2) * (1 + |D|) *
    Real.exp (2 * ((Fintype.card R : ℝ) + 2) * |D|)) ^ 2 *
    (1 + |D| + (|D| + (1 + |D|) * |D|)) ^ Fintype.card R / 2, by positivity, ?_⟩
  intro Ω α L K₁ K₂ _ _ _ _ _ _ _ P _ μ _ _ E hE hEi π hπ X b q hq hX u hd hb f hf hfi hfi₁ d ε m
    hd0 hdε r₁ r₂ hr hm
  obtain ⟨hu, h2d, hb3⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  rw [perceptronRhat_eq_integral_sq_integral_tilted]
  exact abs_integral_mul_comp_mul_comp_cavity_field_sub_le P μ hE hEi hπ X b
    (fun x => (hu.abs_le x).trans (le_abs_self D)) hf hfi hfi₁ hq.1 hq.2 hX hu.differentiable
    hu.differentiable_deriv (fun x => (hu.abs_deriv_le x).trans (le_abs_self D))
    (fun x => (hu.abs_deriv₂_le x).trans (le_abs_self D)) hd0 hdε hu.differentiable_deriv h2d
    (fun x => (hu.abs_deriv_le x).trans (le_abs_self D))
    (fun x => (hu.abs_deriv₂_le x).trans (le_abs_self D))
    (fun x => (hb3 x).trans (le_abs_self D)) hr hm

/-- **Proposition 2.3.5 (2.62), general form with conjugate exponents.** The bound of
`exists_abs_integral_deriv_mul_deriv_sub_rhat_mul_le` for a bounded observable `f`, with the overlap
error estimated by Hölder's inequality. -/
theorem exists_abs_integral_deriv_mul_deriv_sub_rhat_mul_le_holder (R : Type uR) [Fintype R]
    (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type uΩ} {α : Type uα} {L : Type uL} {K₁ : Type uK₁} {K₂ : Type uK₂}
      [MeasurableSpace Ω] [MeasurableSpace α] [Finite L] [MeasurableSpace L]
      [MeasurableSingletonClass L] [Fintype K₁] [Fintype K₂]
      (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ]
      {E : Ω → α → ℝ}, (Measurable fun p : Ω × α => E p.1 p.2) →
      (∀ ω, Integrable (fun a => Real.exp (E ω a)) μ) →
      ∀ {π : α → L}, Measurable π → ∀ (X : L → K₁ → ℝ) (b : K₂ → ℝ) {q : ℝ},
      q ∈ Set.Icc (0 : ℝ) 1 → (∀ l, X l ⬝ᵥ X l + b ⬝ᵥ b = 1) → ∀ {u : ℝ → ℝ},
      (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
      ∀ {f : Ω → (R → α) → ℝ}, (Measurable fun p : Ω × (R → α) => f p.1 p.2) →
      ∀ {Mf : ℝ}, (∀ ω a, |f ω a| ≤ Mf) → ∀ {d : L → L → ℝ} {ε : ℝ}, (∀ l l', 0 ≤ d l l') →
      (∀ l l', |q - X l ⬝ᵥ X l'| ≤ d l l' + ε) → ∀ {r₁ r₂ : R}, r₁ ≠ r₂ →
      ∀ {p₁ p₂ : ℝ}, p₁.HolderConjugate p₂ →
      |(∫ p : Ω × (K₁ → ℝ), ∫ a : R → α × (K₂ → ℝ), f p.1 (fun r => (a r).1) *
          (deriv u (X (π (a r₁).1) ⬝ᵥ p.2 + b ⬝ᵥ (a r₁).2) *
            deriv u (X (π (a r₂).1) ⬝ᵥ p.2 + b ⬝ᵥ (a r₂).2))
          ∂(Measure.pi fun _ : R => ((μ.tilted (E p.1)).prod γ[K₂]).tilted
            fun x => u (X (π x.1) ⬝ᵥ p.2 + b ⬝ᵥ x.2)) ∂(P.prod γ[K₁])) -
        perceptronRhat u q * ∫ p : Ω × (K₁ → ℝ), ∫ a : R → α × (K₂ → ℝ),
          f p.1 (fun r => (a r).1) ∂(Measure.pi fun _ : R => ((μ.tilted (E p.1)).prod
            γ[K₂]).tilted fun x => u (X (π x.1) ⬝ᵥ p.2 + b ⬝ᵥ x.2)) ∂(P.prod γ[K₁])| ≤
      C * ((∫ p : Ω × (K₁ → ℝ), ∫ a : R → α × (K₂ → ℝ), |f p.1 fun r => (a r).1| ^ p₁
          ∂(Measure.pi fun _ : R => ((μ.tilted (E p.1)).prod γ[K₂]).tilted
            fun x => u (X (π x.1) ⬝ᵥ p.2 + b ⬝ᵥ x.2)) ∂(P.prod γ[K₁])) ^ (1 / p₁) *
        (∫ p : Ω × (K₁ → ℝ), ∫ a : Fin 2 → α × (K₂ → ℝ), d (π (a 0).1) (π (a 1).1) ^ p₂
          ∂(Measure.pi fun _ : Fin 2 => ((μ.tilted (E p.1)).prod γ[K₂]).tilted
            fun x => u (X (π x.1) ⬝ᵥ p.2 + b ⬝ᵥ x.2)) ∂(P.prod γ[K₁])) ^ (1 / p₂) +
        ε * ∫ p : Ω × (K₁ → ℝ), ∫ a : R → α × (K₂ → ℝ), |f p.1 fun r => (a r).1|
          ∂(Measure.pi fun _ : R => ((μ.tilted (E p.1)).prod γ[K₂]).tilted
            fun x => u (X (π x.1) ⬝ᵥ p.2 + b ⬝ᵥ x.2)) ∂(P.prod γ[K₁])) := by
  obtain ⟨C, hC, key⟩ := exists_abs_integral_deriv_mul_deriv_sub_rhat_mul_le R D
  refine ⟨C, hC, ?_⟩
  intro Ω α L K₁ K₂ _ _ _ _ _ _ _ P _ μ _ _ E hE hEi π hπ X b q hq hX u hd hb f hf Mf hfb d ε
    hd0 hdε r₁ r₂ hr p₁ p₂ hp
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  obtain ⟨Md, hMd⟩ := (Set.finite_range fun p : L × L => d p.1 p.2).bddAbove
  have habs (x : ℝ) : |(|x| ^ p₁)| = |x| ^ p₁ := abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)
  obtain ⟨hfi, hfi₁⟩ := integrable_pi_tilted_and_integrable_integral_abs_of_ae_abs_le (P := P)
    (μ := μ) hE hf (ae_of_all _ fun ω => ae_of_all _ (hfb ω))
  obtain ⟨hfp, hfp₁⟩ := integrable_pi_tilted_and_integrable_integral_abs_of_ae_abs_le (P := P)
    (μ := μ) (G := fun ω a => |f ω a| ^ p₁) (M := Mf ^ p₁) hE (hf.norm.pow_const p₁)
    (ae_of_all _ fun ω => ae_of_all _ fun a => (habs _).trans_le
      (Real.rpow_le_rpow (abs_nonneg _) (hfb ω a) hp.pos.le))
  simp only [habs] at hfp₁
  exact key P μ hE hEi hπ X b hq hX hd hb hf hfi hfi₁ hd0 hdε hr fun i j hij =>
    integral_integral_pi_tilted_prod_abs_mul_le_holder P γ[K₁] μ γ[K₂] hE hEi hf
      ((Option.some_injective _).comp (Option.some_injective _)) hij
      (V := fun w x => u (X (π x.1) ⬝ᵥ w + b ⬝ᵥ x.2))
      (hu.measurable.comp (measurable_dotProduct_label_add_dotProduct_label hπ X fun _ => b))
      (fun _ _ => hu.abs_le _) (d := fun x y => d (π x) (π y))
      ((measurable_of_countable fun p : L × L => d p.1 p.2).comp
        ((hπ.comp measurable_fst).prodMk (hπ.comp measurable_snd)))
      (fun _ _ => hd0 _ _) (fun x y => hMd ⟨(π x, π y), rfl⟩) hp hfp hfp₁

section SmartPath

variable {N M : ℕ} {R : Type uR} [Fintype R] {u : ℝ → ℝ} {D t q : ℝ}

/-- The Gibbs law of one replica of the smart path with `M` constraints and one new field. -/
local notation "ν[" N ", " M ", " u ", " t ", " p "]" => Measure.tilted (Measure.prod
  (Measure.tilted (smartPathBase N M) (smartPathEnergy u t (Prod.fst p))) γ[Unit])
  fun x : SmartPathState N M × (Unit → ℝ) => u (cavityCoef N t (Prod.fst (Prod.fst x)) ⬝ᵥ
    Prod.snd p + (fun _ : Unit => Real.sqrt ((1 - t) / (N + 1))) ⬝ᵥ Prod.snd x)

/-- The distance of the overlap of two spin configurations from `q`. -/
local notation "δ[" N ", " q "](" σ ", " τ ")" => |((∑ i, (((Prod.fst σ i : ℤˣ) : ℤ) : ℝ) *
  (((Prod.fst τ i : ℤˣ) : ℤ) : ℝ)) + (((Prod.snd σ : ℤˣ) : ℤ) : ℝ) *
    (((Prod.snd τ : ℤˣ) : ℤ) : ℝ)) / (N + 1) - q|

private theorem measurable_comp_cavity_field (hu : Measurable u) (t : ℝ) :
    Measurable fun p : (Fin N ⊕ Unit → ℝ) × (SmartPathState N M × (Unit → ℝ)) =>
      u (cavityCoef N t p.2.1.1 ⬝ᵥ p.1 +
        (fun _ => Real.sqrt ((1 - t) / (N + 1))) ⬝ᵥ p.2.2) :=
  hu.comp (measurable_dotProduct_label_add_dotProduct_label (K_aux := Unit)
    (measurable_fst : Measurable (Prod.fst : SmartPathState N M → PerceptronSpin N))
    (cavityCoef N t) fun _ _ => Real.sqrt ((1 - t) / (N + 1)))

omit [Fintype R] in
private theorem measurable_old_observable {f : SmartPathDisorder N M → (R → SmartPathState N M) → ℝ}
    (hf : Measurable fun p : SmartPathDisorder N M × (R → SmartPathState N M) => f p.1 p.2) :
    Measurable fun p : SmartPathDisorder N M × (R → SmartPathState N M) × (R → ℝ) =>
      f p.1 p.2.1 := hf.comp (by fun_prop : Measurable fun p : SmartPathDisorder N M ×
        (R → SmartPathState N M) × (R → ℝ) => (p.1, p.2.1))

/-- **Proposition 2.3.5 (2.62) for the smart path, general form.** The bound of
`exists_abs_integral_deriv_mul_deriv_sub_rhat_mul_le` for the last of `M + 1` constraints. Here `m`
bounds the averages of `|f| |R - q|` for all pairs of the replicas of `f` and two fresh ones. -/
theorem exists_abs_integral_smartPath_deriv_mul_sub_rhat_le (R : Type uR) [Fintype R] (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N M : ℕ) {r₁ r₂ : R}, r₁ ≠ r₂ →
      ∀ {t q : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ (variance : ℝ≥0) {u : ℝ → ℝ},
      (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
      ∀ {f : SmartPathDisorder N M → (R → SmartPathState N M) → ℝ},
      (Measurable fun p : SmartPathDisorder N M × (R → SmartPathState N M) => f p.1 p.2) →
      (∀ᵐ ω ∂(smartPathDisorder (Measure.pi fun _ : Fin M => γ[Fin N]) variance), Integrable (f ω)
        (Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathEnergy u t ω))) →
      Integrable (fun ω => ∫ a, |f ω a|
          ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathEnergy u t ω)))
        (smartPathDisorder (Measure.pi fun _ : Fin M => γ[Fin N]) variance) → ∀ {m : ℝ},
      (∀ i j : Option (Option R), i ≠ j →
        ∫ p, ∫ a : Option (Option R) → SmartPathState N M × (Unit → ℝ),
          |f p.1 (fun r => (a (some (some r))).1)| * δ[N, q]((a i).1.1, (a j).1.1)
            ∂(Measure.pi fun _ : Option (Option R) => ν[N, M, u, t, p]) ∂((smartPathDisorder
              (Measure.pi fun _ : Fin M => γ[Fin N]) variance).prod γ[Fin N ⊕ Unit]) ≤ m) →
      |(∫ ω, ∫ a : R → SmartPathState N (M + 1),
          f ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2) (fun r => ((a r).1, Fin.init (a r).2)) *
            (deriv u (smartPathField t ω (a r₁) (Fin.last M)) *
              deriv u (smartPathField t ω (a r₂) (Fin.last M)))
          ∂(Measure.pi fun _ : R => (smartPathBase N (M + 1)).tilted (smartPathEnergy u t ω))
          ∂(smartPathDisorder (Measure.pi fun _ : Fin (M + 1) => γ[Fin N]) variance)) -
        perceptronRhat u q * ∫ ω, ∫ a : R → SmartPathState N (M + 1),
          f ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2) (fun r => ((a r).1, Fin.init (a r).2))
          ∂(Measure.pi fun _ : R => (smartPathBase N (M + 1)).tilted (smartPathEnergy u t ω))
          ∂(smartPathDisorder (Measure.pi fun _ : Fin (M + 1) => γ[Fin N]) variance)| ≤
      C * (m + 1 / (N + 1) * ∫ ω, ∫ a : R → SmartPathState N (M + 1),
        |f ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2) (fun r => ((a r).1, Fin.init (a r).2))|
          ∂(Measure.pi fun _ : R => (smartPathBase N (M + 1)).tilted (smartPathEnergy u t ω))
          ∂(smartPathDisorder (Measure.pi fun _ : Fin (M + 1) => γ[Fin N]) variance)) := by
  obtain ⟨C, hC, key⟩ := exists_abs_integral_deriv_mul_deriv_sub_rhat_mul_le R D
  refine ⟨C, hC, fun N M r₁ r₂ hr t q ht hq variance u hd hb f hf hfi hfi₁ m hm => ?_⟩
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hu' : Measurable (deriv u) := hu.differentiable_deriv.continuous.measurable
  have hW := integral_integral_smartPath_succ_eq_cavity_field hu.measurable (fun x => hu.le x) t
    variance (Ψ := fun ω a S => f ω a * (deriv u (S r₁) * deriv u (S r₂)))
    ((measurable_old_observable hf).mul (by fun_prop))
  have hU := integral_integral_smartPath_succ_eq_cavity_field hu.measurable (fun x => hu.le x) t
    variance (Ψ := fun ω a (_ : R → ℝ) => f ω a) (measurable_old_observable hf)
  have hA := integral_integral_smartPath_succ_eq_cavity_field hu.measurable (fun x => hu.le x) t
    variance (Ψ := fun ω a (_ : R → ℝ) => |f ω a|) (measurable_old_observable hf).norm
  dsimp only at hW hU hA
  rw [hW, hU, hA]
  exact key (smartPathDisorder (Measure.pi fun _ : Fin M => γ[Fin N]) variance) (smartPathBase N M)
    (E := smartPathEnergy u t) (measurable_smartPathEnergy hu.measurable t)
    (fun ω => integrable_exp_perceptron_smart_path_energy hu.measurable hu.le ω t) (π := Prod.fst)
    measurable_fst (cavityCoef N t) (fun _ : Unit => Real.sqrt ((1 - t) / (N + 1))) hq (fun σ => by
      simpa [dotProduct, sq] using cavityCoef_dotProduct_self_add ht σ) hd hb hf hfi hfi₁
    (d := fun σ τ => δ[N, q](σ, τ)) (fun _ _ => abs_nonneg _)
    (abs_sub_cavityCoef_dotProduct_le ht q) hr hm

/-- **Proposition 2.3.5, Eq. (2.62), `(1, ∞)` endpoint.** -/
theorem abs_integral_smartPath_deriv_mul_sub_rhat_le_first_moment
    (R : Type uR) [Fintype R] (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {r₁ r₂ : R}, r₁ ≠ r₂ →
        ∀ {t q : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (variance : ℝ≥0)
        {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ {f : SmartPathDisorder N M → (R → SmartPathState N M) → ℝ},
        (Measurable fun p : SmartPathDisorder N M × (R → SmartPathState N M) => f p.1 p.2) →
        let P₀ := smartPathDisorder (Measure.pi fun _ : Fin M =>
          Measure.pi fun _ : Fin N => gaussianReal 0 1) variance
        let μ₀ (ω : SmartPathDisorder N M) :=
          (smartPathBase N M).tilted (smartPathEnergy u t ω)
        let P₁ := smartPathDisorder (Measure.pi fun _ : Fin (M + 1) =>
          Measure.pi fun _ : Fin N => gaussianReal 0 1) variance
        let μ₁ (ω : SmartPathDisorder N (M + 1)) :=
          (smartPathBase N (M + 1)).tilted (smartPathEnergy u t ω)
        let f_ext (ω : SmartPathDisorder N (M + 1)) (a : R → SmartPathState N (M + 1)) : ℝ :=
          f ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2) (fun r => ((a r).1, Fin.init (a r).2))
        let average (g : SmartPathDisorder N (M + 1) → (R → SmartPathState N (M + 1)) → ℝ) :=
          ∫ ω, ∫ a, g ω a ∂(Measure.pi fun _ : R => μ₁ ω) ∂P₁
        let weighted := average fun ω a =>
          f_ext ω a * (deriv u (smartPathField t ω (a r₁) (Fin.last M)) *
            deriv u (smartPathField t ω (a r₂) (Fin.last M)))
        let unweighted := average f_ext
        let firstMoment := average fun ω a => |f_ext ω a|
        (∀ᵐ ω ∂P₀, Integrable (f ω) (Measure.pi fun _ : R => μ₀ ω)) →
        Integrable (fun ω => ∫ a, |f ω a| ∂(Measure.pi fun _ : R => μ₀ ω)) P₀ →
        |weighted - perceptronRhat u q * unweighted| ≤ K * ((2 + 1 / (N + 1)) * firstMoment) := by
  obtain ⟨C, hC, key⟩ := exists_abs_integral_smartPath_deriv_mul_sub_rhat_le R D
  refine ⟨C, hC, ?_⟩
  intro N M r₁ r₂ hr t q ht hq variance u hd hb f hf P₀ μ₀ P₁ μ₁ f_ext average weighted unweighted
    I₁ hfi hfi₁
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hA := integral_integral_smartPath_succ_eq_cavity_field hu.measurable (fun x => hu.le x) t
    variance (Ψ := fun ω a (_ : R → ℝ) => |f ω a|) (measurable_old_observable hf).norm
  refine (key N M hr ht hq variance hd hb hf hfi hfi₁ (m := I₁ * 2) fun i j hij =>
    (integral_integral_pi_tilted_prod_abs_mul_le_first_moment P₀ γ[Fin N ⊕ Unit]
      (smartPathBase N M) γ[Unit] (E := smartPathEnergy u t)
      (measurable_smartPathEnergy hu.measurable t)
      (fun ω => integrable_exp_perceptron_smart_path_energy hu.measurable hu.le ω t) hf hfi hfi₁
      ((Option.some_injective _).comp (Option.some_injective _)) hij
      (V := fun w x => u (cavityCoef N t x.1.1 ⬝ᵥ w +
        (fun _ : Unit => Real.sqrt ((1 - t) / (N + 1))) ⬝ᵥ x.2))
      (measurable_comp_cavity_field hu.measurable t) (fun _ _ => hu.abs_le _)
      (d := fun a b : SmartPathState N M => δ[N, q](a.1, b.1))
      (measurable_perceptron_overlap_sub q (by fun_prop) (by fun_prop))
      (fun _ _ => abs_nonneg _)
      fun _ _ => abs_perceptron_overlap_sub_le_two hq _ _).trans_eq
        (congrArg (· * 2) hA.symm)).trans_eq ?_
  change C * (I₁ * 2 + 1 / (N + 1) * I₁) = C * ((2 + 1 / (N + 1)) * I₁)
  ring

/-- **Proposition 2.3.5, Eq. (2.62), interior Hölder exponents.** -/
theorem abs_integral_smartPath_deriv_mul_sub_rhat_le_holder
    (R : Type uR) [Fintype R] (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {r₁ r₂ : R}, r₁ ≠ r₂ →
        ∀ {t q : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (variance : ℝ≥0)
        {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ {f : SmartPathDisorder N M → (R → SmartPathState N M) → ℝ},
        (Measurable fun p : SmartPathDisorder N M × (R → SmartPathState N M) => f p.1 p.2) →
        ∀ {p₁ p₂ : ℝ}, p₁.HolderConjugate p₂ →
        let P₀ := smartPathDisorder (Measure.pi fun _ : Fin M =>
          Measure.pi fun _ : Fin N => gaussianReal 0 1) variance
        let μ₀ (ω : SmartPathDisorder N M) :=
          (smartPathBase N M).tilted (smartPathEnergy u t ω)
        let P₁ := smartPathDisorder (Measure.pi fun _ : Fin (M + 1) =>
          Measure.pi fun _ : Fin N => gaussianReal 0 1) variance
        let μ₁ (ω : SmartPathDisorder N (M + 1)) :=
          (smartPathBase N (M + 1)).tilted (smartPathEnergy u t ω)
        let f_ext (ω : SmartPathDisorder N (M + 1)) (a : R → SmartPathState N (M + 1)) : ℝ :=
          f ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2) (fun r => ((a r).1, Fin.init (a r).2))
        let d_spin (σ τ : PerceptronSpin N) : ℝ :=
          |((∑ i, ((σ.1 i : ℤ) : ℝ) * ((τ.1 i : ℤ) : ℝ)) +
            ((σ.2 : ℤ) : ℝ) * ((τ.2 : ℤ) : ℝ)) / (N + 1) - q|
        let average (g : SmartPathDisorder N (M + 1) → (R → SmartPathState N (M + 1)) → ℝ) :=
          ∫ ω, ∫ a, g ω a ∂(Measure.pi fun _ : R => μ₁ ω) ∂P₁
        let weighted := average fun ω a =>
          f_ext ω a * (deriv u (smartPathField t ω (a r₁) (Fin.last M)) *
            deriv u (smartPathField t ω (a r₂) (Fin.last M)))
        let unweighted := average f_ext
        let firstMoment := average fun ω a => |f_ext ω a|
        let observableMoment := average fun ω a => |f_ext ω a| ^ p₁
        let overlapMoment : ℝ :=
          ∫ ω, ∫ a : Fin 2 → SmartPathState N (M + 1),
            d_spin (a 0).1 (a 1).1 ^ p₂ ∂(Measure.pi fun _ : Fin 2 => μ₁ ω) ∂P₁
        (∀ᵐ ω ∂P₀, Integrable (fun a => |f ω a| ^ p₁) (Measure.pi fun _ : R => μ₀ ω)) →
        Integrable (fun ω => ∫ a, |f ω a| ^ p₁ ∂(Measure.pi fun _ : R => μ₀ ω)) P₀ →
        |weighted - perceptronRhat u q * unweighted| ≤
          K * (observableMoment ^ (1 / p₁) * overlapMoment ^ (1 / p₂) +
            1 / (N + 1) * firstMoment) := by
  obtain ⟨C, hC, key⟩ := exists_abs_integral_smartPath_deriv_mul_sub_rhat_le R D
  refine ⟨C, hC, ?_⟩
  intro N M r₁ r₂ hr t q ht hq variance u hd hb f hf p₁ p₂ hp P₀ μ₀ P₁ μ₁ f_ext d_spin average
    weighted unweighted I₁ A₀ B₀ hfp hfp₁
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  obtain ⟨hfi, hfi₁⟩ := integrable_pi_tilted_and_integrable_integral_abs_of_rpow P₀
    (μ := smartPathBase N M) (measurable_smartPathEnergy hu.measurable t) hf hp.lt.le hfp hfp₁
  have hA := integral_integral_smartPath_succ_eq_cavity_field hu.measurable (fun x => hu.le x) t
    variance (Ψ := fun ω a (_ : R → ℝ) => |f ω a| ^ p₁)
    ((measurable_old_observable hf).norm.pow_const p₁)
  have hB := integral_integral_smartPath_succ_eq_cavity_field hu.measurable (fun x => hu.le x) t
    variance (Ψ := fun (_ : SmartPathDisorder N M) a (_ : Fin 2 → ℝ) =>
      d_spin (a 0).1 (a 1).1 ^ p₂)
    ((measurable_perceptron_overlap_sub q (by fun_prop) (by fun_prop)).pow_const p₂)
  exact key N M hr ht hq variance hd hb hf hfi hfi₁ fun i j hij =>
    (integral_integral_pi_tilted_prod_abs_mul_le_holder P₀ γ[Fin N ⊕ Unit] (smartPathBase N M)
      γ[Unit] (E := smartPathEnergy u t)
      (measurable_smartPathEnergy hu.measurable t)
      (fun ω => integrable_exp_perceptron_smart_path_energy hu.measurable hu.le ω t) hf
      ((Option.some_injective _).comp (Option.some_injective _)) hij
      (V := fun w x => u (cavityCoef N t x.1.1 ⬝ᵥ w +
        (fun _ : Unit => Real.sqrt ((1 - t) / (N + 1))) ⬝ᵥ x.2))
      (measurable_comp_cavity_field hu.measurable t) (fun _ _ => hu.abs_le _)
      (d := fun a b : SmartPathState N M => δ[N, q](a.1, b.1))
      (measurable_perceptron_overlap_sub q (by fun_prop) (by fun_prop))
      (fun _ _ => abs_nonneg _)
      (fun _ _ => abs_perceptron_overlap_sub_le_two hq _ _) hp hfp hfp₁).trans_eq
        (congrArg₂ (fun x y => x ^ (1 / p₁) * y ^ (1 / p₂)) hA.symm hB.symm)

/-- **Proposition 2.3.5, Eq. (2.62), `(∞, 1)` endpoint.** -/
theorem abs_integral_smartPath_deriv_mul_sub_rhat_le_of_ae_abs_le
    (R : Type uR) [Fintype R] (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {r₁ r₂ : R}, r₁ ≠ r₂ →
        ∀ {t q : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (variance : ℝ≥0)
        {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ {f : SmartPathDisorder N M → (R → SmartPathState N M) → ℝ},
        (Measurable fun p : SmartPathDisorder N M × (R → SmartPathState N M) => f p.1 p.2) →
        ∀ {M_f : ℝ},
        let P₀ := smartPathDisorder (Measure.pi fun _ : Fin M =>
          Measure.pi fun _ : Fin N => gaussianReal 0 1) variance
        let μ₀ (ω : SmartPathDisorder N M) :=
          (smartPathBase N M).tilted (smartPathEnergy u t ω)
        let P₁ := smartPathDisorder (Measure.pi fun _ : Fin (M + 1) =>
          Measure.pi fun _ : Fin N => gaussianReal 0 1) variance
        let μ₁ (ω : SmartPathDisorder N (M + 1)) :=
          (smartPathBase N (M + 1)).tilted (smartPathEnergy u t ω)
        let f_ext (ω : SmartPathDisorder N (M + 1)) (a : R → SmartPathState N (M + 1)) : ℝ :=
          f ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2) (fun r => ((a r).1, Fin.init (a r).2))
        let d_spin (σ τ : PerceptronSpin N) : ℝ :=
          |((∑ i, ((σ.1 i : ℤ) : ℝ) * ((τ.1 i : ℤ) : ℝ)) +
            ((σ.2 : ℤ) : ℝ) * ((τ.2 : ℤ) : ℝ)) / (N + 1) - q|
        let average (g : SmartPathDisorder N (M + 1) → (R → SmartPathState N (M + 1)) → ℝ) :=
          ∫ ω, ∫ a, g ω a ∂(Measure.pi fun _ : R => μ₁ ω) ∂P₁
        let weighted := average fun ω a =>
          f_ext ω a * (deriv u (smartPathField t ω (a r₁) (Fin.last M)) *
            deriv u (smartPathField t ω (a r₂) (Fin.last M)))
        let unweighted := average f_ext
        let firstMoment := average fun ω a => |f_ext ω a|
        let overlapMoment : ℝ :=
          ∫ ω, ∫ a : Fin 2 → SmartPathState N (M + 1),
            d_spin (a 0).1 (a 1).1 ∂(Measure.pi fun _ : Fin 2 => μ₁ ω) ∂P₁
        (∀ᵐ ω ∂P₀, ∀ᵐ a ∂(Measure.pi fun _ : R => μ₀ ω), |f ω a| ≤ M_f) →
        |weighted - perceptronRhat u q * unweighted| ≤
          K * (M_f * overlapMoment + 1 / (N + 1) * firstMoment) := by
  obtain ⟨C, hC, key⟩ := exists_abs_integral_smartPath_deriv_mul_sub_rhat_le R D
  refine ⟨C, hC, ?_⟩
  intro N M r₁ r₂ hr t q ht hq variance u hd hb f hf M_f P₀ μ₀ P₁ μ₁ f_ext d_spin average weighted
    unweighted I₁ J₀ hOld
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  obtain ⟨hfi, hfi₁⟩ := integrable_pi_tilted_and_integrable_integral_abs_of_ae_abs_le
    (measurable_smartPathEnergy hu.measurable t) hf hOld
  have hB := integral_integral_smartPath_succ_eq_cavity_field hu.measurable (fun x => hu.le x) t
    variance (Ψ := fun (_ : SmartPathDisorder N M) a (_ : Fin 2 → ℝ) => d_spin (a 0).1 (a 1).1)
    (measurable_perceptron_overlap_sub q (by fun_prop) (by fun_prop))
  exact key N M hr ht hq variance hd hb hf hfi hfi₁ fun i j hij =>
    (integral_integral_pi_tilted_prod_abs_mul_le_of_ae_abs_le P₀ γ[Fin N ⊕ Unit]
      (smartPathBase N M) γ[Unit] (E := smartPathEnergy u t)
      (measurable_smartPathEnergy hu.measurable t)
      (fun ω => integrable_exp_perceptron_smart_path_energy hu.measurable hu.le ω t) hf
      ((Option.some_injective _).comp (Option.some_injective _)) hij
      (V := fun w x => u (cavityCoef N t x.1.1 ⬝ᵥ w +
        (fun _ : Unit => Real.sqrt ((1 - t) / (N + 1))) ⬝ᵥ x.2))
      (measurable_comp_cavity_field hu.measurable t) (fun _ _ => hu.abs_le _)
      (d := fun a b : SmartPathState N M => δ[N, q](a.1, b.1))
      (measurable_perceptron_overlap_sub q (by fun_prop) (by fun_prop))
      (fun _ _ => abs_nonneg _)
      (fun _ _ => abs_perceptron_overlap_sub_le_two hq _ _) hOld).trans_eq
        (congrArg (M_f * ·) hB.symm)

end SmartPath

end SpinGlasses
