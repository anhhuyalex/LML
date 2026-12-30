/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.LogAverageTruncation
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiCompInjective
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The free energy of a Gaussian field as a function of the covariances of finitely many replicas

Let `G` be a probability measure on a measurable space `S`, and let `g : S → Ω → ℝ` be a jointly
measurable centered Gaussian process with covariance `𝔼 g s g t = C (q s t)`, where `q : S → S → X`
has values in a topological space `X` and `C : X → ℝ` is continuous. Points `s₁, …, s_m` of `S`
chosen independently with law `G` are called replicas. The main theorem says that the free energy
`𝔼 log ∫ φ (g s) dG(s)` is, up to `ε`, the average over `m` replicas of one bounded continuous
function of the array `(q s_l s_l')`. The number `m` and the function depend only on `ε`, `φ`, `C`
and on a bound for the variances of `g`. They do not depend on `S`, `G`, `q` and `g`.

For `S` the unit sphere of a Hilbert space and `q` the inner product this is Theorem 1.3 of
[Panchenko, 2013] for every probability measure on the sphere, and not only for atomic ones.

## Proof

1. The free energy is approximated by `𝔼 p (∫ φ (clamp_a (g s)) dG(s))` with a polynomial `p`
(`exists_polynomial_integral_log_integral_approx`). 2. By Fubini's theorem the `k`-th moment of
`∫ ψ (g s) dG(s)` is the average over `k` replicas of `𝔼 ∏ₗ ψ (g (s l))`, which is the integral of
`∏ₗ ψ (x l)` under the centered Gaussian law with the covariance matrix of `g (s 1), …, g (s k)`
(`integrable_and_integral_integral_pow_comp_eq`, Eq. (1.67)). 3. This Gaussian integral is bounded,
and continuous in the covariance matrix (`continuousOn_integral_prod_multivariateGaussian`). 4. The
finitely many numbers `k ≤ deg p` of replicas are replaced by their maximum, since the law of the
first `k` of `m` replicas is `G^k`.

## Main results

* `ProbabilityTheory.exists_gram_approx_measure`: the approximation by the Gaussian integrals of
  step 2, for a measurable `φ`.
* `ProbabilityTheory.exists_continuousOn_gram_approx_measure`: the approximation by one function of
  the array `(q s_l s_l')`.
* `ProbabilityTheory.exists_continuousOn_gram_approx_two_cosh_exp_measure`: the same for the
  difference `𝔼 log ∫ 2 cosh (z s) dG(s) - 𝔼 log ∫ exp (y s) dG(s)` of the free energies of two
  processes.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Function
open scoped NNReal Matrix

namespace ProbabilityTheory

section Replicas

/-- **The moments of an average of a Gaussian process are averages over replicas (Panchenko Eq.
(1.67)).** Let `g` be a jointly measurable centered Gaussian process and `ψ` a bounded measurable
function. The `k`-th moment of `∫ ψ (g s) dG(s)` is the `G^k`-average of the integral of
`∏ₗ ψ (x l)` under the centered Gaussian law with covariance matrix `(𝔼 g (s l) g (s l'))`. Both
sides are integrals of integrable functions. -/
theorem integrable_and_integral_integral_pow_comp_eq {S Ω : Type*} {mS : MeasurableSpace S}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {G : Measure S} [IsProbabilityMeasure G]
    {g : S → Ω → ℝ} {ψ : ℝ → ℝ}
    (hgm : AEMeasurable (uncurry g) (G.prod P))
    (hg : IsGaussianProcess g P) (h0 : ∀ s, ∫ ω, g s ω ∂P = 0) (hψm : Measurable ψ) {M : ℝ}
    (hψ : ∀ x, |ψ x| ≤ M) (k : ℕ) :
    Integrable (fun s : Fin k → S => ∫ x : EuclideanSpace ℝ (Fin k), ∏ l, ψ (x.ofLp l)
        ∂(multivariateGaussian 0 (Matrix.of fun l l' => ∫ ω, g (s l) ω * g (s l') ω ∂P)))
        (Measure.pi fun _ => G) ∧
      Integrable (fun ω => (∫ s, ψ (g s ω) ∂G) ^ k) P ∧
      ∫ ω, (∫ s, ψ (g s ω) ∂G) ^ k ∂P =
        ∫ s : Fin k → S, (∫ x : EuclideanSpace ℝ (Fin k), ∏ l, ψ (x.ofLp l)
          ∂(multivariateGaussian 0 (Matrix.of fun l l' => ∫ ω, g (s l) ω * g (s l') ω ∂P)))
          ∂(Measure.pi fun _ => G) := by
  have hP := hg.isProbabilityMeasure
  have hm : ∀ l : Fin k, AEMeasurable (fun p : (Fin k → S) × Ω => g (p.1 l) p.2)
      ((Measure.pi fun _ : Fin k => G).prod P) := fun l =>
    hgm.comp_quasiMeasurePreserving
      ((measurePreserving_eval (fun _ : Fin k => G) l).prod (.id P)).quasiMeasurePreserving
  have hi : Integrable (fun p : (Fin k → S) × Ω => ∏ l, ψ (g (p.1 l) p.2))
      ((Measure.pi fun _ : Fin k => G).prod P) :=
    Integrable.of_bound (Finset.aemeasurable_fun_prod _ fun l _ =>
      hψm.comp_aemeasurable (hm l)).aestronglyMeasurable (M ^ k) (ae_of_all _ fun p => by
        simpa only [Real.norm_eq_abs, Finset.card_univ, Fintype.card_fin] using
          Finset.univ.abs_prod_le_pow_card fun (l : Fin k) _ => hψ (g (p.1 l) p.2))
  have e1 : ∀ ω, ∫ s : Fin k → S, ∏ l, ψ (g (s l) ω) ∂(Measure.pi fun _ => G) =
      (∫ s, ψ (g s ω) ∂G) ^ k := fun ω => by
    simpa using integral_fintype_prod_eq_pow (ι := Fin k) (μ := G) (fun s => ψ (g s ω))
  have e2 : ∀ s : Fin k → S, ∫ ω, ∏ l, ψ (g (s l) ω) ∂P =
      ∫ x : EuclideanSpace ℝ (Fin k), ∏ l, ψ (x.ofLp l)
        ∂(multivariateGaussian 0 (Matrix.of fun l l' => ∫ ω, g (s l) ω * g (s l') ω ∂P)) :=
    fun s => integral_comp_comp_eq_integral_multivariateGaussian
      (f := fun y : Fin k → ℝ => ∏ l, ψ (y l))
      (hg.comp_right s).hasGaussianLaw_pi (fun l => h0 (s l)) id
      (Finset.measurable_prod _ fun l _ => hψm.comp (measurable_pi_apply l))
  have h1 := hi.integral_prod_left
  have h2 := hi.integral_prod_right
  have h3 := integral_integral_swap (f := fun (s : Fin k → S) ω => ∏ l, ψ (g (s l) ω)) hi
  simp only [e1, e2] at h1 h2 h3
  exact ⟨h1, h2, h3.symm⟩

/-- **Continuity of the Gaussian integrals in the overlaps (Panchenko Eq. (1.67)).** For a bounded
continuous `ψ` and a continuous covariance function `C` on a topological space `X`, the integral of
`∏ₗ ψ (x l)` under the centered Gaussian law with covariance matrix `(C (Q l l'))` is a continuous
function of the array `Q`, on the set of arrays for which this matrix is positive semidefinite. -/
theorem continuousOn_integral_prod_multivariateGaussian {X : Type*} [TopologicalSpace X]
    {C : X → ℝ} {ψ : ℝ → ℝ} (hC : Continuous C)
    (hψ : Continuous ψ) {M : ℝ} (hM : ∀ x, |ψ x| ≤ M) (k : ℕ) :
    ContinuousOn (fun Q : Fin k → Fin k → X =>
      ∫ x : EuclideanSpace ℝ (Fin k), ∏ l, ψ (x.ofLp l)
        ∂(multivariateGaussian 0 (Matrix.of fun l l' => C (Q l l'))))
      {Q | (Matrix.of fun l l' => C (Q l l')).PosSemidef} := by
  have hf : Continuous fun x : EuclideanSpace ℝ (Fin k) => ∏ l, ψ (x.ofLp l) := by fun_prop
  have hbd : ∀ x : EuclideanSpace ℝ (Fin k), ‖∏ l, ψ (x.ofLp l)‖ ≤ M ^ k := fun x => by
    simpa only [Real.norm_eq_abs, Finset.card_univ, Fintype.card_fin] using
      Finset.univ.abs_prod_le_pow_card fun (l : Fin k) _ => hM (x.ofLp l)
  have hmat : Continuous fun Q : Fin k → Fin k → X => (Matrix.of fun l l' => C (Q l l')) := by
    fun_prop
  exact (continuousOn_integral_multivariateGaussian hf hbd).comp hmat.continuousOn fun Q hQ => hQ

/-- The Gaussian integrals of `continuousOn_integral_prod_multivariateGaussian` are bounded by
`M ^ k`. -/
theorem abs_integral_prod_multivariateGaussian_le {ψ : ℝ → ℝ} {M : ℝ} (hM : ∀ x, |ψ x| ≤ M)
    {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) :
    |∫ x : EuclideanSpace ℝ (Fin k), ∏ l, ψ (x.ofLp l) ∂(multivariateGaussian 0 S)| ≤ M ^ k := by
  have := norm_integral_le_of_norm_le_const (μ := multivariateGaussian 0 S) (C := M ^ k)
    (f := fun x : EuclideanSpace ℝ (Fin k) => ∏ l, ψ (x.ofLp l))
    (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs, Finset.card_univ, Fintype.card_fin] using
        Finset.univ.abs_prod_le_pow_card fun (l : Fin k) _ => hM (x.ofLp l))
  simpa [Real.norm_eq_abs] using this

end Replicas

section Approx

universe u u'
variable {φ : ℝ → ℝ} {A B : ℝ}

/-- **Approximation of the free energy of a Gaussian process by Gaussian integrals over replicas.**
Let `φ > 0` be measurable with `φ x ≤ A e^{|x|}` and `(φ x)⁻¹ ≤ B e^{|x|}`. For every `ε > 0` and
`v` there are a truncation level `a ≥ 0` and a polynomial `p` such that, for every probability
measure `G` and every jointly measurable centered Gaussian process `g` with `𝔼 (g s)² ≤ v`, the free
energy `𝔼 log ∫ φ (g s) dG(s)` differs by at most `ε` from
`∑ₖ pₖ ∫ F_k(𝔼 g (s l) g (s l')) dG^k(s)`, where `F_k(M)` is the integral of `∏ₗ φ (clamp_a (x l))`
under the centered Gaussian law with covariance matrix `M` (Panchenko Eqs. (1.64)–(1.67)). The
Gaussian law makes `P` a probability measure. -/
theorem exists_gram_approx_measure (v : ℝ≥0) (hφm : Measurable φ) (hφ : ∀ x, 0 < φ x)
    (hA : ∀ x, φ x ≤ A * Real.exp |x|) (hB : ∀ x, (φ x)⁻¹ ≤ B * Real.exp |x|) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ a : ℝ, 0 ≤ a ∧ ∃ p : Polynomial ℝ,
      ∀ (S : Type u) [MeasurableSpace S] (G : Measure S) [IsProbabilityMeasure G]
        (Ω : Type u') [MeasurableSpace Ω] (P : Measure Ω) (g : S → Ω → ℝ),
        AEMeasurable (uncurry g) (G.prod P) → IsGaussianProcess g P →
        (∀ s, ∫ ω, g s ω ∂P = 0) → (∀ s, ∫ ω, g s ω ^ 2 ∂P ≤ v) →
        |∫ ω, Real.log (∫ s, φ (g s ω) ∂G) ∂P -
          ∑ k ∈ range (p.natDegree + 1), p.coeff k * ∫ s : Fin k → S,
            (∫ x : EuclideanSpace ℝ (Fin k), ∏ l, φ (max (-a) (min (x.ofLp l) a))
              ∂(multivariateGaussian 0
                (Matrix.of fun l l' => ∫ ω, g (s l) ω * g (s l') ω ∂P)))
              ∂(Measure.pi fun _ => G)| ≤ ε := by
  obtain ⟨a, ha, p, hp⟩ := exists_polynomial_integral_log_integral_approx v hφm hφ hA hB hε
  refine ⟨a, ha, p, fun S _ G _ Ω _ P g hgm hg h0 hv => ?_⟩
  have hP := hg.isProbabilityMeasure
  have h := hp G P g hgm fun s => by
    simpa using (hg.hasGaussianLaw_eval s).hasSubgaussianMGF_of_integral_sq_le (h0 s) (hv s)
  have hk := integrable_and_integral_integral_pow_comp_eq
    (ψ := fun x => φ (max (-a) (min x a))) hgm hg h0
    (hφm.comp (measurable_const.max (measurable_id.min measurable_const)))
    (abs_comp_clamp_le hφ hA ha)
  simp_rw [Polynomial.eval_eq_sum_range] at h
  rw [integral_finsetSum _ fun k _ => (hk k).2.1.const_mul _] at h
  simpa only [integral_const_mul, (hk _).2.2] using h

/-- **The free energy of a Gaussian process is approximated by one function of the overlaps of
finitely many replicas.** Let `C` be a continuous function on a topological space `X`. For every
`ε > 0` there are `m` and a bounded function `F` of arrays in `X^{m × m}`, continuous on the set of
arrays `Q` for which `(C (Q l l'))` is positive semidefinite, with the following property. If `g` is
a jointly measurable centered Gaussian process with `𝔼 g s g t = C (q s t)` and `𝔼 (g s)² ≤ v`, then
`|𝔼 log ∫ φ (g s) dG(s) - ∫ F (q (s l) (s l')) dG^m(s)| ≤ ε`. -/
theorem exists_continuousOn_gram_approx_measure {X : Type*} [TopologicalSpace X] {C : X → ℝ}
    (hC : Continuous C) (v : ℝ≥0) (hφc : Continuous φ) (hφ : ∀ x, 0 < φ x)
    (hA : ∀ x, φ x ≤ A * Real.exp |x|) (hB : ∀ x, (φ x)⁻¹ ≤ B * Real.exp |x|) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (m : ℕ) (F : (Fin m → Fin m → X) → ℝ),
      ContinuousOn F {Q | (Matrix.of fun l l' => C (Q l l')).PosSemidef} ∧
      (∃ M, ∀ Q, |F Q| ≤ M) ∧
      ∀ (S : Type u) [MeasurableSpace S] (G : Measure S) [IsProbabilityMeasure G]
        (q : S → S → X) (Ω : Type u') [MeasurableSpace Ω] (P : Measure Ω) (g : S → Ω → ℝ),
        AEMeasurable (uncurry g) (G.prod P) → IsGaussianProcess g P →
        (∀ s, ∫ ω, g s ω ∂P = 0) → (∀ s, ∫ ω, g s ω ^ 2 ∂P ≤ v) →
        (∀ s t, ∫ ω, g s ω * g t ω ∂P = C (q s t)) →
        Integrable (fun s : Fin m → S => F fun l l' => q (s l) (s l')) (Measure.pi fun _ => G) ∧
        |∫ ω, Real.log (∫ s, φ (g s ω) ∂G) ∂P -
          ∫ s : Fin m → S, F (fun l l' => q (s l) (s l')) ∂(Measure.pi fun _ => G)| ≤ ε := by
  obtain ⟨a, ha, p, hp⟩ := exists_gram_approx_measure.{u, u'} v hφc.measurable hφ hA hB hε
  have hψc : Continuous fun x : ℝ => φ (max (-a) (min x a)) := by fun_prop
  have hψ := abs_comp_clamp_le hφ hA ha
  have hk : ∀ k : Fin (p.natDegree + 1), (k : ℕ) ≤ p.natDegree := fun k => Nat.lt_succ_iff.1 k.isLt
  refine ⟨p.natDegree, fun Q => ∑ k : Fin (p.natDegree + 1), p.coeff k *
    ∫ x : EuclideanSpace ℝ (Fin k), ∏ l, φ (max (-a) (min (x.ofLp l) a)) ∂(multivariateGaussian 0
        (Matrix.of fun l l' => C (Q (Fin.castLE (hk k) l) (Fin.castLE (hk k) l')))),
    continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ?_,
    ⟨∑ k : Fin (p.natDegree + 1), |p.coeff k| * (A * Real.exp a) ^ (k : ℕ), fun Q => ?_⟩, ?_⟩
  · have hr : Continuous fun Q : Fin p.natDegree → Fin p.natDegree → X =>
        fun l l' : Fin k => Q (Fin.castLE (hk k) l) (Fin.castLE (hk k) l') := by fun_prop
    exact (continuousOn_integral_prod_multivariateGaussian hC hψc hψ k).comp hr.continuousOn
      fun Q hQ => hQ.submatrix (Fin.castLE (hk k))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_integral_prod_multivariateGaussian_le hψ _) (abs_nonneg _)
  · intro S _ G _ q Ω _ P g hgm hg h0 hv hq
    have h := hp S G Ω P g hgm hg h0 hv
    have hi := fun k : ℕ => (integrable_and_integral_integral_pow_comp_eq
      (ψ := fun x => φ (max (-a) (min x a))) hgm hg h0 hψc.measurable hψ k).1
    simp only [hq, Finset.sum_range] at h hi
    have hmp : ∀ k : Fin (p.natDegree + 1), MeasurePreserving
        (fun (s : Fin p.natDegree → S) (l : Fin k) => s (Fin.castLE (hk k) l))
        (Measure.pi fun _ => G) (Measure.pi fun _ => G) := fun k =>
      ⟨by fun_prop, Measure.pi_map_comp_of_injective (fun _ => G) (Fin.castLE_injective (hk k))⟩
    have hi' : ∀ k : Fin (p.natDegree + 1), Integrable (fun s : Fin p.natDegree → S => p.coeff k *
        ∫ x : EuclideanSpace ℝ (Fin k), ∏ l, φ (max (-a) (min (x.ofLp l) a))
          ∂(multivariateGaussian 0 (Matrix.of fun l l' =>
            C (q (s (Fin.castLE (hk k) l)) (s (Fin.castLE (hk k) l'))))))
        (Measure.pi fun _ => G) := fun k =>
      ((hmp k).integrable_comp_of_integrable (hi k)).const_mul _
    refine ⟨integrable_finsetSum _ fun k _ => hi' k, ?_⟩
    rw [integral_finsetSum _ fun k _ => hi' k]
    convert h using 6 with k
    rw [integral_const_mul, ← (hmp k).map_eq, integral_map (hmp k).aemeasurable
      ((hmp k).map_eq ▸ (hi k).aestronglyMeasurable)]


/-- **Theorem 1.3 of Panchenko (Eq. (1.64)) for every probability measure.** Let `Cz`, `Cy` be
continuous functions on a topological space `X`. For every `ε > 0` there are `m` and a bounded
function `F` of arrays in `X^{m × m}`, continuous on the set of arrays `Q` for which `(Cz (Q l l'))`
and `(Cy (Q l l'))` are positive semidefinite, with the following property. Let `z`, `y` be jointly
measurable centered Gaussian processes with `𝔼 z s z t = Cz (q s t)`, `𝔼 y s y t = Cy (q s t)` and
variances at most `vz`, `vy`. Then
`𝔼 log ∫ 2 cosh (z s) dG(s) - 𝔼 log ∫ exp (y s) dG(s)` differs by at most `ε` from the average of
`F (q (s l) (s l'))` over `m` replicas with law `G`. -/
theorem exists_continuousOn_gram_approx_two_cosh_exp_measure {X : Type*} [TopologicalSpace X]
    {Cz Cy : X → ℝ} (hCz : Continuous Cz) (hCy : Continuous Cy) (vz vy : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (m : ℕ) (F : (Fin m → Fin m → X) → ℝ),
      ContinuousOn F {Q | (Matrix.of fun l l' => Cz (Q l l')).PosSemidef ∧
        (Matrix.of fun l l' => Cy (Q l l')).PosSemidef} ∧ (∃ M, ∀ Q, |F Q| ≤ M) ∧
      ∀ (S : Type u) [MeasurableSpace S] (G : Measure S) [IsProbabilityMeasure G] (q : S → S → X)
        (Ω : Type u') [MeasurableSpace Ω] (P : Measure Ω) (z : S → Ω → ℝ)
        (Ω' : Type u') [MeasurableSpace Ω'] (P' : Measure Ω') (y : S → Ω' → ℝ),
        AEMeasurable (uncurry z) (G.prod P) → IsGaussianProcess z P →
        (∀ s, ∫ ω, z s ω ∂P = 0) → (∀ s, ∫ ω, z s ω ^ 2 ∂P ≤ vz) →
        (∀ s t, ∫ ω, z s ω * z t ω ∂P = Cz (q s t)) →
        AEMeasurable (uncurry y) (G.prod P') → IsGaussianProcess y P' →
        (∀ s, ∫ ω, y s ω ∂P' = 0) → (∀ s, ∫ ω, y s ω ^ 2 ∂P' ≤ vy) →
        (∀ s t, ∫ ω, y s ω * y t ω ∂P' = Cy (q s t)) →
        |((∫ ω, Real.log (∫ s, 2 * Real.cosh (z s ω) ∂G) ∂P) -
            ∫ ω, Real.log (∫ s, Real.exp (y s ω) ∂G) ∂P') -
          ∫ s : Fin m → S, F (fun l l' => q (s l) (s l')) ∂(Measure.pi fun _ => G)| ≤ ε := by
  obtain ⟨m₁, F₁, hF₁, ⟨M₁, hM₁⟩, h₁⟩ := exists_continuousOn_gram_approx_measure.{u, u'} hCz vz
    (φ := fun x => 2 * Real.cosh x) (by fun_prop) (fun x => by positivity)
    Real.two_cosh_le_exp_abs_mul Real.inv_two_cosh_le_exp_abs_mul (half_pos hε)
  obtain ⟨m₂, F₂, hF₂, ⟨M₂, hM₂⟩, h₂⟩ := exists_continuousOn_gram_approx_measure.{u, u'} hCy vy
    Real.continuous_exp Real.exp_pos exp_le_exp_abs_mul inv_exp_le_exp_abs_mul (half_pos hε)
  have hm₁ := le_max_left m₁ m₂
  have hm₂ := le_max_right m₁ m₂
  refine ⟨max m₁ m₂, fun Q => F₁ (fun l l' => Q (Fin.castLE hm₁ l) (Fin.castLE hm₁ l')) -
    F₂ fun l l' => Q (Fin.castLE hm₂ l) (Fin.castLE hm₂ l'), ?_,
    ⟨M₁ + M₂, fun Q => (abs_sub _ _).trans (add_le_add (hM₁ _) (hM₂ _))⟩, ?_⟩
  · have hr : ∀ {k : ℕ} (hk : k ≤ max m₁ m₂), Continuous fun (Q : Fin (max m₁ m₂) →
        Fin (max m₁ m₂) → X) (l l' : Fin k) => Q (Fin.castLE hk l) (Fin.castLE hk l') :=
      fun hk => by fun_prop
    refine (hF₁.comp (hr hm₁).continuousOn fun Q hQ => ?_).sub
      (hF₂.comp (hr hm₂).continuousOn fun Q hQ => ?_)
    · exact hQ.1.submatrix (Fin.castLE hm₁)
    · exact hQ.2.submatrix (Fin.castLE hm₂)
  · intro S _ G _ q Ω _ P z Ω' _ P' y hzm hz hz0 hzv hzc hym hy hy0 hyv hyc
    obtain ⟨hi₁, hb₁⟩ := h₁ S G q Ω P z hzm hz hz0 hzv hzc
    obtain ⟨hi₂, hb₂⟩ := h₂ S G q Ω' P' y hym hy hy0 hyv hyc
    have hmp : ∀ {k : ℕ} (hk : k ≤ max m₁ m₂), MeasurePreserving
        (fun (s : Fin (max m₁ m₂) → S) (l : Fin k) => s (Fin.castLE hk l))
        (Measure.pi fun _ => G) (Measure.pi fun _ => G) := fun hk =>
      ⟨by fun_prop, Measure.pi_map_comp_of_injective (fun _ => G) (Fin.castLE_injective hk)⟩
    have e₁ := integral_map (hmp hm₁).aemeasurable
      ((hmp hm₁).map_eq ▸ hi₁.aestronglyMeasurable)
    have e₂ := integral_map (hmp hm₂).aemeasurable
      ((hmp hm₂).map_eq ▸ hi₂.aestronglyMeasurable)
    rw [(hmp hm₁).map_eq] at e₁
    rw [(hmp hm₂).map_eq] at e₂
    have e₃ := integral_sub ((hmp hm₁).integrable_comp_of_integrable hi₁)
      ((hmp hm₂).integrable_comp_of_integrable hi₂)
    simp only [Function.comp_def] at e₃
    rw [e₃, ← e₁, ← e₂]
    rw [abs_le] at hb₁ hb₂ ⊢
    constructor <;> linarith [hb₁.1, hb₁.2, hb₂.1, hb₂.2]

end Approx

end ProbabilityTheory
