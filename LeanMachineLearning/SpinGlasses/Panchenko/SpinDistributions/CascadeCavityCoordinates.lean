/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.LogAverageTruncation
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentSignsInRandomFields
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.GuerraBound
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.OverlapLawExistence
public import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.CavityOverlapFunctional
import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.GaussianCascadeDensity
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.OverlapLawSpace
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.BolthausenSznitman
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.GhirlandaGuerra
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The cavity coordinates of a Ruelle cascade

Attach `n` independent signs to the leaves of a Ruelle cascade, and tilt the weights by a Gaussian
energy with the covariance `(∑ i, e i * e' i) ψ (q (α ∧ β))`. In a sample from the tilted weights
the signs have a simple description: they are independent given the fields, and the sign `i` of the
replica `α` has the mean `tanh (g (z i) (labels i of α))`. Here the replicas are a sample from the
weights of the cascade *without* the density, the labels on the path to `α` are uniform, and `g` is
one measurable function.

## Main results

* `SpinGlasses.ae_integrable_exp_signEnergy`: the tilt is well-defined.
* `SpinGlasses.exists_measurable_integral_cascade_signs`: the law of the signs.
* `SpinGlasses.exists_continuousMap_cavityMean_eq_cascadeSpinMean`: one continuous function of the
  law of the overlaps describes the cavity coordinates of finite systems and of cascades.

## Notation

* `signEnergy(ψ, q; x, z)` is the energy of the signs (local notation);
* `cascadeSpinMean[r, ζ, g; n, Ψ]` is the mean average of a function `Ψ` of the `n` signs of every
  replica, in the description by a cascade (in the namespace `SpinGlasses`).

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 4.3 and 4.4,
  Eqs. (4.25), (4.36), (4.37).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Function Set
open scoped ENNReal NNReal Matrix

namespace SpinGlasses

/-- The law of a family of independent standard Gaussian variables. -/
local notation "γ[" ι "]" => Measure.pi fun _ : ι => gaussianReal 0 1

/-- The energy of the signs `e` at the leaf `α`: the field
`√ψ(q 0) y + ∑ i, √(ψ(q (i + 1)) - ψ(q i)) (label i of α)`, with one independent copy for every
sign. -/
local notation "signEnergy(" ψ ", " q "; " x ", " z ")" =>
  (√(ψ (q 0)) • fun i => ((Prod.snd x i : ℤ) : ℝ)) ⬝ᵥ Prod.fst z +
    ∑ p : Fin _, (√(ψ (q (p + 1)) - ψ (q p)) • fun i => ((Prod.snd x i : ℤ) : ℝ)) ⬝ᵥ
      leafLabel (Prod.snd z) (Prod.fst x) p

/-- The mean average of the function `Ψ` of `n` signs of finitely many replicas, in the description
by a cascade. The replicas `σ k` are a sample of leaves from the cascade with the parameters `ζ`.
The sign `i` of the replica `k` has the mean `tanh (g (y i) (labels i of σ k))`, where the `y i` are
standard Gaussian and the labels are uniform. -/
scoped notation "cascadeSpinMean[" r ", " ζ ", " g "; " n ", " Ψ "]" =>
  ∫ z : (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → Fin n → unitInterval)) ×
      (Fin n → ℝ),
    ∑' σ : _ → Fin r → ℕ, (∏ k, cascadeWeight(r, Prod.fst (Prod.fst z); σ k)) *
      signMean[Ψ; fun k i => tanh (g (Prod.snd z i) fun p =>
        leafLabel (Prod.snd (Prod.fst z)) (σ k) p i)]
    ∂Measure.prod (Measure.prod cascadeLaw(ζ) labelLaw(fun _ =>
      Measure.pi fun _ => (volume : Measure unitInterval))) (Measure.pi fun _ => gaussianReal 0 1)

variable {r : ℕ} {ζ q : ℕ → ℝ} {ψ : ℝ → ℝ}

/-- The energy of the signs is a sum over the sites. -/
theorem signEnergy_eq_sum (ψ : ℝ → ℝ) (q : ℕ → ℝ) {n : ℕ} (x : (Fin r → ℕ) × (Fin n → ℤˣ))
    (z : (Fin n → ℝ) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → Fin n → ℝ)) :
    signEnergy(ψ, q; x, z) = ∑ i, ((x.2 i : ℤ) : ℝ) * (√(ψ (q 0)) * z.1 i +
      ∑ p : Fin r, √(ψ (q (p + 1)) - ψ (q p)) * leafLabel z.2 x.1 p i) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring

theorem measurable_signEnergy (ψ : ℝ → ℝ) (q : ℕ → ℝ) (n : ℕ) :
    Measurable (uncurry fun (x : (Fin r → ℕ) × (Fin n → ℤˣ))
      (z : (Fin n → ℝ) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → Fin n → ℝ)) => signEnergy(ψ, q; x, z)) :=
  measurable_from_prod_countable_right fun x => by
    simp only [uncurry, leafLabel_def]
    generalize (fun i => ((x.2 i : ℤ) : ℝ)) = s
    simp only [dotProduct]
    fun_prop

theorem isGaussianProcess_signEnergy (ψ : ℝ → ℝ) (q : ℕ → ℝ) (n : ℕ) :
    IsGaussianProcess (fun (x : (Fin r → ℕ) × (Fin n → ℤˣ))
      (z : (Fin n → ℝ) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → Fin n → ℝ)) => signEnergy(ψ, q; x, z))
      (γ[Fin n].prod labelLaw(fun _ => γ[Fin n])) := by
  have h := isGaussianProcess_siteField (q := q) (r := r) ψ
    fun (e : Fin n → ℤˣ) i => ((e i : ℤ) : ℝ)
  exact h.comp_right Prod.swap

/-- For almost all fields, the Gibbs weight of the signs is integrable with respect to a given
probability measure on the leaves. -/
theorem ae_integrable_exp_signEnergy (h0 : 0 ≤ ψ (q 0)) (hψ : ∀ p < r, ψ (q p) ≤ ψ (q (p + 1)))
    (n : ℕ) (G : Measure (Fin r → ℕ)) [IsProbabilityMeasure G] :
    ∀ᵐ z ∂(γ[Fin n].prod labelLaw(fun _ => γ[Fin n])), Integrable
      (fun x : (Fin r → ℕ) × (Fin n → ℤˣ) => exp signEnergy(ψ, q; x, z))
        (G.prod (uniformOn univ)) := by
  have h := (integrable_exp_abs_prod (G := G.prod (uniformOn univ)) (v := (n * ψ (q r)).toNNReal)
    (measurable_signEnergy ψ q n).aemeasurable (fun x =>
      have hx := (isGaussianProcess_signEnergy ψ q n).hasGaussianLaw_eval x
      hx.hasSubgaussianMGF_of_integral_sq_le (integral_siteField ψ _ x.1) (by
        simp_rw [sq]
        rw [integral_siteField_mul h0 hψ, Fin.prefixOverlap_self, Fin.val_last,
          dotProduct_units_cast_self]
        simp)) 1).1.prod_left_ae
  filter_upwards [h] with z hz
  refine hz.mono' ((measurable_of_countable _).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_eq_abs, abs_exp, one_mul]
  exact exp_le_exp.2 (le_abs_self _)

/-- **The cavity coordinates of a Ruelle cascade** (Panchenko, Eqs. (4.25), (4.36), (4.37)). Let
`G` be the random measure on the leaves with the normalized weights of a cascade. Tilt the product
of `G` and of the uniform law of `n` signs by the Gaussian field with the covariance
`(∑ i, e i * e' i) * ψ (q (α ∧ β))`. In a sample from the tilted measure, the signs have the law of
independent signs with the means `tanh (g (z i) (labels i of α))`, where the replicas `α` are a
sample from `G` itself, the `z i` are standard Gaussian and the labels are uniform. The function `g`
does not depend on the number of signs or of replicas. -/
theorem exists_measurable_integral_cascade_signs (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Iio r)) (h0 : 0 ≤ ψ (q 0))
    (hψ : ∀ p < r, ψ (q p) ≤ ψ (q (p + 1))) :
    ∃ g : ℝ → (Fin r → unitInterval) → ℝ, Measurable (uncurry g) ∧
      ∀ {R : Type*} [Fintype R] [DecidableEq R] {n : ℕ} (Ψ : (R → Fin n → ℤˣ) → ℝ)
        {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)}
        [∀ u, IsProbabilityMeasure (G u)],
        (∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ i, leafLabel u α i) / ∑' β : Fin r → ℕ,
          ∏ i, leafLabel u β i) →
        ∫ u, ∫ z, ∫ τ : R → (Fin r → ℕ) × (Fin n → ℤˣ), Ψ (fun k => (τ k).2)
            ∂(Measure.pi fun _ => ((G u).prod (uniformOn univ)).tilted
              fun x : (Fin r → ℕ) × (Fin n → ℤˣ) => signEnergy(ψ, q; x, z))
            ∂(γ[Fin n].prod labelLaw(fun _ => γ[Fin n])) ∂cascadeLaw(ζ) =
        cascadeSpinMean[r, ζ, g; n, Ψ] := by
  have hf : LipschitzWith 1 fun x : ℝ => log (cosh x) := by
    have h := Real.lipschitzWith_log_two_mul_cosh.sub (LipschitzWith.const (log 2))
    simpa [log_mul, (cosh_pos _).ne'] using h
  obtain ⟨g', hg', -, key⟩ := exists_measurable_integral_cascade_tilt_gaussian hζ0 hζ1
    (fun p => √(ψ (q (p + 1)) - ψ (q p))) (f := fun _ : Unit => fun x => log (cosh x))
    (hf.continuous.measurable.comp measurable_snd) (fun _ => hf) hmono
  refine ⟨fun x θ => g' ((), √(ψ (q 0)) * x) θ, by fun_prop, fun {R _ _ n} Ψ {G} _ hG => ?_⟩
  have hb (m : R → Fin n → ℝ) : |signMean[Ψ; fun k i => tanh (m k i)]| ≤ ∑ e, |Ψ e| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_prod_one_add_units_mul_tanh_le_one e m)
  rw [← key (K := R) (Λ := γ[Fin n]) (y := fun x i => ((), √(ψ (q 0)) * x i)) (by fun_prop)
    (H := fun _ m => signMean[Ψ; fun k i => tanh (m k i)])
    (fun _ => by have := continuous_tanh.measurable; fun_prop) (fun _ m => hb m)]
  refine integral_congr_ae (hG.mono fun u hu => integral_congr_ae ?_)
  filter_upwards [ae_integrable_exp_signEnergy h0 hψ n (G u)] with z hz
  simp only [signEnergy_eq_sum] at hz ⊢
  rw [integral_pi_prod_uniformOn_tilted_sum_units_mul (y := fun α i => √(ψ (q 0)) * z.1 i +
    ∑ p : Fin r, √(ψ (q (p + 1)) - ψ (q p)) * leafLabel z.2 α p i) hz
    (fun i => measurable_of_countable _), integral_pi_tilted_eq_tsum_div]
  simp only [measureReal_def, hu]

open scoped CavityPerturbation

/-- **One functional for the finite systems and for the cascades** (Panchenko, Eqs. (4.31) and
(4.37)). Let `f` be continuous on `[-1, 1]` and nondecreasing and nonnegative on `[0, 1]`. For every
function `Ψ` of `n` signs of `m` replicas there is a continuous function `Φ m n Ψ` on the laws of
infinite arrays with two properties.

* For a finite system with the regularizing perturbation, whose field `z` has the covariance
  `f (q a b)`, the value of `Φ m n Ψ` at the law of the overlaps `q` is the mean average of `Ψ`
  over the cavity coordinates.
* At the law of the overlaps of the Ruelle cascade with the parameters `ζ` and `q`, the value is
  `cascadeSpinMean[r, ζ, g; n, Ψ]`, with one measurable function `g` for all `m`, `n` and `Ψ`. -/
theorem exists_continuousMap_cavityMean_eq_cascadeSpinMean {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hfm : MonotoneOn f (Icc 0 1)) (hf0 : 0 ≤ f 0) :
    ∃ Φ : ∀ m n : ℕ, ((Fin m → Fin n → ℤˣ) → ℝ) → C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ),
      (∀ (m n : ℕ) (Ψ : (Fin m → Fin n → ℤˣ) → ℝ) (α : Type) [Fintype α] [DecidableEq α]
        [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (q : α → α → ℝ),
        (∀ a b, q a b ∈ Icc (-1 : ℝ) 1) →
        ∀ A B : Matrix α α ℝ, A.PosSemidef → B.PosSemidef → (∀ a b, A a b = f (q a b)) →
        ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
          (H : Ω₀ → α → ℝ), AEMeasurable H P → ∀ (c : ℝ≥0)
          (Λ : ProbabilityMeasure (ℕ → ℕ → ℝ)),
        (Λ : Measure (ℕ → ℕ → ℝ)) = overlapLaw[P, H, A, B; c; q] →
        Φ m n Ψ Λ = cavityMean[P, H, A, B; n, c;
          fun σ : Fin m → α × (Fin n → ℤˣ) => Ψ fun r => (σ r).2]) ∧
      ∀ {r : ℕ} {ζ q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
        StrictMonoOn ζ (Iio r) → MonotoneOn q (Iic r) → q 0 = 0 → q r = 1 →
        ∃ g : ℝ → (Fin r → unitInterval) → ℝ, Measurable (uncurry g) ∧
          ∀ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ),
            IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
            ((Γ : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1) =
              Measure.sum (fun p : Fin (r + 1) => ENNReal.ofReal
                ((if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1))) •
                  Measure.dirac (q p)) →
            ∀ (m n : ℕ) (Ψ : (Fin m → Fin n → ℤˣ) → ℝ),
              Φ m n Ψ Γ = cascadeSpinMean[r, ζ, g; n, Ψ] := by
  choose Φ hΦ hΦ' using fun m n (Ψ : (Fin m → Fin n → ℤˣ) → ℝ) =>
    exists_continuousMap_cavityMean_eq.{0, 0} hf n Ψ
  refine ⟨Φ, hΦ', fun {r ζ q} hζ0 hζ1 hmono hq hq0 hqr => ?_⟩
  have hqm : ∀ m ≤ r, q m ∈ Icc (0 : ℝ) 1 := fun m hm =>
    ⟨hq0.symm.trans_le (hq (Nat.zero_le r) hm (Nat.zero_le m)),
      (hq hm (le_refl r) hm).trans_eq hqr⟩
  have hψ : ∀ p < r, f (q p) ≤ f (q (p + 1)) := fun p hp =>
    hfm (hqm p hp.le) (hqm (p + 1) hp) (hq hp.le hp p.le_succ)
  have h0 : 0 ≤ f (q 0) := hq0.symm ▸ hf0
  obtain ⟨g, hg, key⟩ := exists_measurable_integral_cascade_signs.{0} (ψ := f) hζ0 hζ1 hmono h0 hψ
  refine ⟨g, hg, fun Γ hΓ h01 m n Ψ => ?_⟩
  obtain ⟨G, hGp, hG⟩ := exists_kernel_cascade r hζ0 hζ1 hmono
  have hl := isGhirlandaGuerraOverlapLaw_cascade hζ0 hζ1 hmono (q := fun p : Fin (r + 1) => q p)
    (fun a b h => hq (Fin.is_le a) (Fin.is_le b) h) hq0 HasLaw.id G.measurable hG rfl
  have hp := isProbabilityMeasure_of_eq_map_bind (P := cascadeLaw(ζ)) G.measurable
    (K := fun α β : Fin r → ℕ => q (Fin.prefixOverlap α β)) rfl
  have hΓe := hΓ.eq_of_map_apply_zero_one_eq (by simpa [hqr] using hl.1) (h01.trans hl.2.symm)
  have hcov : ∀ x y : (Fin r → ℕ) × (Fin n → ℤˣ), ∫ z, signEnergy(f, q; x, z) *
      signEnergy(f, q; y, z) ∂(γ[Fin n].prod labelLaw(fun _ => γ[Fin n])) =
        (∑ k, ((x.2 k : ℤ) : ℝ) * ((y.2 k : ℤ) : ℝ)) * f (q (Fin.prefixOverlap x.1 y.1)) :=
    fun x y => integral_siteField_mul h0 hψ _ _ x.1 y.1
  refine (hΦ m n Ψ (Fin r → ℕ) (fun α β => q (Fin.prefixOverlap α β)) (measurable_of_countable _)
    (fun α β => ⟨by linarith [(hqm _ (Fin.is_le (Fin.prefixOverlap α β))).1],
      (hqm _ (Fin.is_le (Fin.prefixOverlap α β))).2⟩) _ cascadeLaw(ζ) G G.measurable _
    (γ[Fin n].prod labelLaw(fun _ => γ[Fin n])) (fun x z => signEnergy(f, q; x, z))
    (measurable_signEnergy f q n) (isGaussianProcess_signEnergy f q n)
    (fun x => integral_siteField f (fun i => ((x.2 i : ℤ) : ℝ)) x.1) hcov Γ hΓe).trans ?_
  exact key Ψ hG

end SpinGlasses
