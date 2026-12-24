/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
public import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityContraction
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.ReplicaAverage

/-!
# Second-order expansion along the cavity path (Talagrand's Proposition 1.8.1, Eq. (1.216))

For an observable `f` of `n` replicas, `ν(f)` is the `(N+1)`-spin SK average (the coupled endpoint
of the cavity path), `ν₀(f)` the decoupled endpoint, and `ν₀'(f)` the value at the decoupled
endpoint of the first derivative (Eq. (1.151)).  The first-order estimate (1.215) is
`sk_cavity_nu_sub_nu_zero_le` (Proposition 1.6.5); here we prove the second-order estimate
`|ν(f) - ν₀(f) - ν₀'(f)| ≤ K(n, β) ν(|f|^p)^{1/p} ν(|R_{1,2} - q|^{2r})^{1/r}`.

The second derivative is the first-derivative formula applied to the `(n+2)`-replica observable
`f · (replica kernel combination)`; the replicas `Option (Option (Fin n))` are identified with
`Fin (n + 2)` by `finSuccEquiv`.  The Hölder step bounds the average of
`|f| |R_{ab} - q| |R_{cd} - q|` by
`integral_integral_abs_mul_pair_mul_pair_le_Lp_mul_Lq`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **The Hölder step of the second-order estimate.**  Let `F₂` be the `(n+2)`-replica observable
`f · (replica kernel combination)` obtained by differentiating once (the replicas
`Option (Option (Fin n))` identified with `Fin (n+2)` by `e`).  Then the coupled average of
`|F₂| · W`, with `W` the weighted deviation sum over the pairs of `n + 4` replicas, is at most
`8 β² n² (n+2)²` times the Hölder product with the doubled exponent `2 r`. -/
theorem integral_abs_lifted_mul_dev_le (N n : ℕ) (β q h : ℝ)
    (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) {p r : ℝ} (hpr : p.HolderConjugate r)
    (e : Option (Option (Fin n)) ≃ Fin (n + 2)) :
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let U : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := fun a b =>
      β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
        (q - (N + 1 : ℝ)⁻¹ *
          ((fun i : Fin N => (a i.castSucc : ℝ)) ⬝ᵥ fun i : Fin N => (b i.castSucc : ℝ)))
    let dev : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := fun x y =>
      |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (x i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (y i : ℝ)) - q|
    let F₂ : (Fin (n + 2) → Fin (N + 1) → ℤˣ) → ℝ := fun σ =>
      f (fun r => σ (e (some (some r)))) *
        (2 * (∑ p : Fin n × Fin n with p.1 < p.2,
            U (σ (e (some (some p.1)))) (σ (e (some (some p.2))))) -
          2 * (n : ℝ) * ∑ r : Fin n, U (σ (e (some (some r)))) (σ (e (some none))) +
          (n : ℝ) * ((n : ℝ) + 1) * U (σ (e (some none))) (σ (e none)))
    ∫ g, ∫ τ : Option (Option (Fin (n + 2))) → Fin (N + 1) → ℤˣ,
        |F₂ (fun r => τ (some (some r)))| *
          ((∑ p : Fin (n + 2) × Fin (n + 2) with p.1 < p.2,
              dev (τ (some (some p.1))) (τ (some (some p.2)))) +
            ((n + 2 : ℕ) : ℝ) * ∑ r : Fin (n + 2), dev (τ (some (some r))) (τ (some none)) +
            ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) + 1) / 2 * dev (τ (some none)) (τ none))
        ∂(Measure.pi fun _ : Option (Option (Fin (n + 2))) => Measure.count.tilted (Esk g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤
    8 * β ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2 *
      ((∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, |f σ| ^ p
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) ^ (1 / p) *
      (∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, dev (σ 0) (σ 1) ^ (2 * r)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) ^ (1 / r)) := by
  intro Esk U dev F₂
  obtain ⟨ι, _, pr, cw, hpairs, hc, hcw, hW⟩ := exists_replicaPair_weights (Fin n)
  obtain ⟨ι', _, pr', cw', hpairs', hc', hcw', hW'⟩ := exists_replicaPair_weights (Fin (n + 2))
  simp only [Fintype.card_fin] at hcw hW hcw' hW'
  let κ : Option (Option (Fin n)) → Option (Option (Fin (n + 2))) := fun o => some (some (e o))
  have hκ : Function.Injective κ :=
    (Option.some_injective _).comp ((Option.some_injective _).comp e.injective)
  have hρ : Function.Injective fun r : Fin n => κ (some (some r)) :=
    hκ.comp ((Option.some_injective _).comp (Option.some_injective _))
  have hdet (Θ : (Option (Option (Fin (n + 2))) → Fin (N + 1) → ℤˣ) → ℝ) :
      Integrable (fun g => ∫ τ, Θ τ
        ∂(Measure.pi fun _ : Option (Option (Fin (n + 2))) => Measure.count.tilted (Esk g)))
        (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) :=
    integrable_integral_pi_count_tilted_det (g := fun a g => Esk g a) (fun a => by fun_prop) Θ
  -- the sum over the pairs of pairs, each term bounded by Hölder's inequality
  have key := integral_integral_finset_sum_le
    (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
    (fun g => Measure.pi fun _ : Option (Option (Fin (n + 2))) => Measure.count.tilted (Esk g))
    (Finset.univ : Finset (ι × ι')) (fun jj => 2 * β ^ 2 * (cw jj.1 * cw' jj.2))
    (fun jj τ => |f (fun s => τ (κ (some (some s))))| *
      (dev (τ (κ (pr jj.1).1)) (τ (κ (pr jj.1).2)) * dev (τ (pr' jj.2).1) (τ (pr' jj.2).2))) _
    (fun _ _ => Integrable.of_finite) (fun _ => hdet _)
    (fun jj _ => mul_nonneg (by positivity) (mul_nonneg (hc _) (hc' _)))
    (fun jj _ => integral_integral_abs_mul_pair_mul_pair_le_Lp_mul_Lq
      (fun a => (measurable_sk_energy_disorder N β h a).aemeasurable) hpr hρ f
      (D := dev) (fun _ _ => abs_nonneg _)
      (fun h => hpairs jj.1 (hκ h)) (hpairs' jj.2))
  have hprod (u : ι → ℝ) (v : ι' → ℝ) :
      (∑ j, u j) * ∑ j', v j' = ∑ jj : ι × ι', u jj.1 * v jj.2 := by
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine ((integral_mono (hdet _) (hdet _) fun g => integral_mono Integrable.of_finite
    Integrable.of_finite fun τ => ?_).trans key).trans_eq ?_
  · have hU := (abs_sk_cavity_angle_combination_le N n β q (fun o => τ (κ o))).trans_eq
      (congrArg _ (hW dev fun o => τ (κ o)))
    beta_reduce
    rw [hW' dev τ]
    refine (mul_le_mul_of_nonneg_right ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left hU (abs_nonneg _)))
      (Finset.sum_nonneg fun j' _ => mul_nonneg (hc' j') (abs_nonneg _))).trans_eq ?_
    rw [← mul_assoc, mul_assoc _ (∑ j, _), hprod, Finset.mul_sum]
    exact Finset.sum_congr rfl fun jj _ => by ring
  · rw [← Finset.mul_sum, ← hprod cw cw', hcw, hcw']
    push_cast
    ring

/-- **The second derivative of the cavity path** (the second step of the proof of Proposition
1.8.1). Along the angle `s`, the first-derivative average `G` of an observable `f` of `n` replicas
has derivative `sin s cos s · D`, and on `[0, π/2]` one has
`|D| ≤ 16 n² (n+2)² β⁴ exp (4 (n+4)² β²) ν(|f|^p)^{1/p} ν(|R_{1,2} - q|^{2r})^{1/r}`. -/
theorem exists_hasDerivAt_sk_cavity_angle_deriv_le (N n : ℕ) (β q h : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) {p r : ℝ}
    (hpr : p.HolderConjugate r) (s : ℝ) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let U : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := fun a b =>
      β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
        (q - (N + 1 : ℝ)⁻¹ *
          ((fun i : Fin N => (a i.castSucc : ℝ)) ⬝ᵥ fun i : Fin N => (b i.castSucc : ℝ)))
    ∃ D, HasDerivAt (fun s => ∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ, f (fun r => τ (some (some r))) *
          (2 * (∑ p : Fin n × Fin n with p.1 < p.2,
              U (τ (some (some p.1))) (τ (some (some p.2)))) -
            2 * (n : ℝ) * ∑ r : Fin n, U (τ (some (some r))) (τ (some none)) +
            (n : ℝ) * ((n : ℝ) + 1) * U (τ (some none)) (τ none))
          ∂(Measure.pi fun _ : Option (Option (Fin n)) => Measure.count.tilted (E s g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
        (Real.sin s * Real.cos s * D) s ∧
      (s ∈ Set.Icc (0 : ℝ) (π / 2) → |D| ≤
        16 * (n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2 * β ^ 4 * Real.exp (4 * ((n : ℝ) + 4) ^ 2 * β ^ 2) *
          ((∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, |f σ| ^ p
              ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (Esk g))
            ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) ^ (1 / p) *
          (∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, |(N + 1 : ℝ)⁻¹ *
                ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) -
                q| ^ (2 * r)
              ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (Esk g))
            ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) ^ (1 / r))) := by
  intro B E Esk U
  let e : Option (Option (Fin n)) ≃ Fin (n + 2) :=
    (Equiv.optionCongr (finSuccEquiv n).symm).trans (finSuccEquiv (n + 1)).symm
  -- the first-derivative average is an average over `n + 2` replicas
  let F₂ : (Fin (n + 2) → Fin (N + 1) → ℤˣ) → ℝ := fun σ => f (fun r => σ (e (some (some r)))) *
    (2 * (∑ p : Fin n × Fin n with p.1 < p.2,
        U (σ (e (some (some p.1)))) (σ (e (some (some p.2))))) -
      2 * (n : ℝ) * ∑ r : Fin n, U (σ (e (some (some r)))) (σ (e (some none))) +
      (n : ℝ) * ((n : ℝ) + 1) * U (σ (e (some none))) (σ (e none)))
  refine ⟨_, (hasDerivAt_integral_sk_cavity_path_angle_offDiag N (n + 2) β q h hq F₂ s
    ).congr_of_eventuallyEq (.of_forall fun s => integral_congr_ae (ae_of_all _ fun g' =>
      integral_congr_ae (ae_of_all _ fun ω => integral_pi_comp_equiv e _))), fun hs => ?_⟩
  refine (abs_sk_cavity_angle_derivative_le N (n + 2) β q h hq F₂ hs).trans
    ((mul_le_mul_of_nonneg_left (integral_abs_lifted_mul_dev_le N n β q h f hpr e)
      (by positivity)).trans_eq ?_)
  rw [show ((n + 2 : ℕ) : ℝ) + 2 = (n : ℝ) + 4 by push_cast; ring]
  ring

/-- **Talagrand's Proposition 1.8.1, Eq. (1.216).**  For an observable `f` of `n` replicas and
conjugate exponents `p, r`,
`|ν(f) - ν₀(f) - ν₀'(f)| ≤ K(n, β) ν(|f|^p)^{1/p} ν(|R_{1,2} - q|^{2r})^{1/r}`,
where `ν` is the `(N+1)`-spin SK average (the coupled endpoint of the cavity path), `ν₀` the
decoupled endpoint (angle `π/2`) and `ν₀'(f)` the value there of the first derivative (Eq. (1.151),
with the truncated overlap `R⁻`).  The constant is `4 n² (n+2)² β⁴ exp (4 (n+4)² β²)`. -/
theorem sk_cavity_nu_sub_nu_zero_sub_deriv_le (N n : ℕ) (β q h : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) {p r : ℝ}
    (hpr : p.HolderConjugate r) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let K : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityKernel% N β q)
    let dev : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := fun x y =>
      |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (x i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (y i : ℝ)) - q|
    |(∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
      (∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) -
      (∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ,
          f (fun r => τ (some (some r))) *
            ((∑ p : Fin n × Fin n with p.1 < p.2,
                K (τ (some (some p.1))) (τ (some (some p.2)))) -
              (n : ℝ) * ∑ r : Fin n, K (τ (some (some r))) (τ (some none)) +
              (n : ℝ) * ((n : ℝ) + 1) / 2 * K (τ (some none)) (τ none))
        ∂(Measure.pi fun _ : Option (Option (Fin n)) => Measure.count.tilted
          (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))| ≤
    4 * (n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2 * β ^ 4 * Real.exp (4 * ((n : ℝ) + 4) ^ 2 * β ^ 2) *
      ((∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, |f σ| ^ p
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) ^ (1 / p) *
      (∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, dev (σ 0) (σ 1) ^ (2 * r)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) ^ (1 / r)) := by
  intro B E Esk K dev
  let P₀ : Measure (FinPairs N → ℝ) := Measure.pi fun _ : FinPairs N => gaussianReal 0 1
  let P : Measure ((Fin N → ℝ) × ℝ) :=
    (Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1)
  let U : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := fun a b =>
    β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
      (q - (N + 1 : ℝ)⁻¹ *
        ((fun i : Fin N => (a i.castSucc : ℝ)) ⬝ᵥ fun i : Fin N => (b i.castSucc : ℝ)))
  have hKU (a b : Fin (N + 1) → ℤˣ) : K a b = -U a b := by simp only [U, K]; ring
  -- in the angle `s`, the first derivative of the cavity path is `sin s cos s · G s`
  have h2 := Real.abs_sub_sub_half_le_of_second_order
    (hasDerivAt_integral_sk_cavity_path_angle_offDiag N n β q h hq f)
    (exists_hasDerivAt_sk_cavity_angle_deriv_le N n β q h hq f hpr)
  have hpt (τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ) :
      f (fun r => τ (some (some r))) *
        ((∑ p : Fin n × Fin n with p.1 < p.2, K (τ (some (some p.1))) (τ (some (some p.2)))) -
          (n : ℝ) * ∑ r : Fin n, K (τ (some (some r))) (τ (some none)) +
          (n : ℝ) * ((n : ℝ) + 1) / 2 * K (τ (some none)) (τ none)) =
      -(1 / 2) * (f (fun r => τ (some (some r))) *
        (2 * (∑ p : Fin n × Fin n with p.1 < p.2,
            U (τ (some (some p.1))) (τ (some (some p.2)))) -
          2 * (n : ℝ) * ∑ r : Fin n, U (τ (some (some r))) (τ (some none)) +
          (n : ℝ) * ((n : ℝ) + 1) * U (τ (some none)) (τ none))) := by
    simp only [hKU, Finset.sum_neg_distrib]
    ring
  simp only [hpt, integral_const_mul]
  rw [← integral_sk_cavity_path_zero N n β q h f, ← abs_neg]
  refine (le_of_eq (congrArg abs ?_)).trans (h2.trans_eq ?_)
  · ring
  · ring

/-- **Talagrand's Eq. (1.216) with `τ₁ = τ₂ = 2`.**  For an observable `f` of `n` replicas,
`|ν(f) - ν₀(f) - ν₀'(f)| ≤ K(n, β) ν(f²)^{1/2} ν((R_{1,2} - q)⁴)^{1/2}`,
where `ν` is the `(N+1)`-spin SK average (the coupled endpoint of the cavity path), `ν₀` the
decoupled endpoint (angle `π/2`) and `ν₀'(f)` the value there of the first derivative (Eq. (1.151),
with the truncated overlap `R⁻`).  The constant is `4 n² (n+2)² β⁴ exp (4 (n+4)² β²)`. -/
theorem sk_cavity_nu_sub_nu_zero_sub_deriv_le_two (N n : ℕ) (β q h : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let K : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityKernel% N β q)
    |(∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
      (∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) -
      (∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ,
          f (fun r => τ (some (some r))) *
            ((∑ p : Fin n × Fin n with p.1 < p.2,
                K (τ (some (some p.1))) (τ (some (some p.2)))) -
              (n : ℝ) * ∑ r : Fin n, K (τ (some (some r))) (τ (some none)) +
              (n : ℝ) * ((n : ℝ) + 1) / 2 * K (τ (some none)) (τ none))
        ∂(Measure.pi fun _ : Option (Option (Fin n)) => Measure.count.tilted
          (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))| ≤
    4 * (n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2 * β ^ 4 * Real.exp (4 * ((n : ℝ) + 4) ^ 2 * β ^ 2) *
      (Real.sqrt (∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ ^ 2
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) *
      Real.sqrt (∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 4
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1))) := by
  intro B E Esk K
  have := sk_cavity_nu_sub_nu_zero_sub_deriv_le N n β q h hq f Real.HolderConjugate.two_two
  have e4 : ∀ x : ℝ, |x| ^ (2 * (2 : ℝ)) = x ^ 4 := fun x => by
    rw [show (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Even.pow_abs ⟨2, rfl⟩ x
  simp only [Real.rpow_two, sq_abs, e4, ← Real.sqrt_eq_rpow] at this
  exact this

/-- **Proposition 1.8.1 for a bounded observable, with the second moment of the overlap.** For an
observable `|f| ≤ A` of `n` replicas `|ν(f) - ν₀(f) - ν₀'(f)| ≤ K(n, β) A ν((R₁₂ - q)²)`. This is
the case `τ₂ = 1` of Eq. (1.216), which follows from the case `τ₂ > 1` by a limit, because
`|R₁₂ - q| ≤ 2`. -/
theorem sk_cavity_nu_sub_nu_zero_sub_deriv_le_of_abs_le (N n : ℕ) (β q h : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) {A : ℝ}
    (hA : ∀ σ, |f σ| ≤ A) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let K : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityKernel% N β q)
    |(∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
      (∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) -
      (∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ,
          f (fun r => τ (some (some r))) *
            ((∑ p : Fin n × Fin n with p.1 < p.2,
                K (τ (some (some p.1))) (τ (some (some p.2)))) -
              (n : ℝ) * ∑ r : Fin n, K (τ (some (some r))) (τ (some none)) +
              (n : ℝ) * ((n : ℝ) + 1) / 2 * K (τ (some none)) (τ none))
        ∂(Measure.pi fun _ : Option (Option (Fin n)) => Measure.count.tilted
          (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))| ≤
    4 * (n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2 * β ^ 4 * Real.exp (4 * ((n : ℝ) + 4) ^ 2 * β ^ 2) * A *
      ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
  intro B E Esk K
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA fun _ _ => 1)
  refine le_mul_of_forall_holderConjugate (m := 4) (by norm_num) fun p r hpr => ?_
  refine (sk_cavity_nu_sub_nu_zero_sub_deriv_le N n β q h hq f hpr).trans ?_
  rw [mul_assoc _ A]
  have hr := hpr.symm.pos
  have hT (σ : Fin 2 → Fin (N + 1) → ℤˣ) :
      |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ (2 * r) ≤
      4 ^ r / 4 * ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2 := by
    have h1 := abs_inv_mul_units_dotProduct_sub_le_two (c := (N : ℝ) + 1) (by simp)
      (abs_le.2 ⟨by linarith [hq.1], hq.2⟩) (σ 0) (σ 1)
    set y := (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q
    have h2 : |y| ^ 2 / 4 ≤ 1 := by nlinarith [abs_nonneg y]
    calc |y| ^ (2 * r) = 4 ^ r * (|y| ^ 2 / 4) ^ r := by
          rw [← Real.mul_rpow (by norm_num) (by positivity), mul_div_cancel₀ _ four_ne_zero,
            Real.rpow_mul (abs_nonneg y), Real.rpow_two]
      _ ≤ 4 ^ r * (|y| ^ 2 / 4) := by
          gcongr
          exact Real.rpow_le_self_of_le_one (by positivity) h2 hpr.symm.lt.le
      _ = _ := by rw [sq_abs]; ring
  gcongr
  · -- the moment of the observable
    obtain ⟨-, -, hmono, hconst⟩ := sk_replica_avg_calculus N n β h _ fun _ => rfl
    have h1 := (hmono (fun σ => |f σ| ^ p) (fun _ => A ^ p) fun σ =>
      Real.rpow_le_rpow (abs_nonneg _) (hA σ) hpr.pos.le).trans_eq (hconst _)
    refine (Real.rpow_le_rpow (integral_nonneg fun _ => integral_nonneg fun _ => by positivity)
      h1 (by have := hpr.pos; positivity)).trans_eq ?_
    rw [one_div, Real.rpow_rpow_inv hA0 hpr.pos.ne']
  · -- the moment of the overlap
    obtain ⟨-, hsmul, hmono, -⟩ := sk_replica_avg_calculus N 2 β h _ fun _ => rfl
    have h1 := (hmono _ _ hT).trans_eq (hsmul _ _)
    refine (Real.rpow_le_rpow (integral_nonneg fun _ => integral_nonneg fun _ => by positivity)
      h1 (by positivity)).trans_eq ?_
    rw [div_mul_eq_mul_div, mul_div_assoc, one_div, Real.mul_rpow (by positivity) (div_nonneg
      (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _) (by norm_num))]
    exact congrArg (· * _) (Real.rpow_rpow_inv (by norm_num) hr.ne')

end SpinGlasses
