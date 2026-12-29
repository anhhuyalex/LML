/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.RatioBound
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKLastSpinApprox
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.GibbsCavityDeviation
import LeanMachineLearning.SpinGlasses.Talagrand.SpinDecorrelation.SKCorrelationDecay
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapConcentration.SKOverlapConcentration
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.GibbsGramMoments
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Energy
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteHyperbolic
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingCavityIdentity
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKGaussianFluctuation
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.SiteSymmetry

/-!
# Adding a spin barely moves an old magnetization (Talagrand, Lemma 1.7.4, Eq. (1.186))

For `4 β₀² < 1` and the `(N+1)`-spin SK system at `|β| ≤ β₀`, with `β_- = β √(N/(N+1))`,
`𝔼 (⟨σ_i⟩ - ⟨σ_i⟩_-)² ≤ K / (N+1)` for every old site `i < N`
(`SpinGlasses.sk_old_spin_cavity_approx`).

The proof has three steps.

1. *Cavity formula.*  `⟨σ_i⟩ - ⟨σ_i⟩_- = ⟨σ̇_i cosh L⟩_- / ⟨cosh L⟩_-` with `⟨cosh L⟩_- ≥ 1`
   (`integral_comp_castSucc_sub_integral`), so the square is at most `⟨σ̇_i cosh L⟩_-²`
   (`integral_sq_sk_old_spin_deviation_le`).
2. *Model-independent estimate.*  The Gaussian average over the new couplings and the sum over the
   sites of this square is at most `N Λ (17/2) E⟨(R - q)²⟩` (`sum_integral_gibbs_cosh_sq_le`).
3. *Site symmetry.*  The disorder average of the square does not depend on the site
   (`integral_sum_sum_centered_perm`), so each site gets `1/N` of the sum, and the overlap moment
   is `K / N` (`sk_overlap_moment_le_of_exp_unif`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace SpinGlasses

/-- **Cavity formula for an old magnetization.**  In the `(N+1)`-spin SK system the Gibbs mean of
an old spin differs from its mean in the `N`-spin system at `β_- = β √(N/(N+1))` by
`⟨σ̇_i cosh L⟩_- / ⟨cosh L⟩_-`, where `L ρ = β (N+1)^{-1/2} ∑_j y_j ρ_j + h` and `y` are the
couplings of the new spin. -/
theorem sk_old_spin_deviation_eq {N : ℕ} (hN : 0 < N) (β h : ℝ) (g : FinPairs (N + 1) → ℝ)
    (i : Fin N) :
    (∫ σ : Fin (N + 1) → ℤˣ, ((σ i.castSucc : ℤ) : ℝ)
        ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g))) -
      ∫ a, ((a i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N
        (β * Real.sqrt ((N : ℝ) / (N + 1))) h (skCavityDisorderEquiv N g).1)) =
    (∫ a, (((a i : ℤ) : ℝ) - ∫ a', ((a' i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N
          (β * Real.sqrt ((N : ℝ) / (N + 1))) h (skCavityDisorderEquiv N g).1))) *
        Real.cosh ((Real.sqrt ((N : ℝ) + 1))⁻¹ * β *
          ∑ j, (skCavityDisorderEquiv N g).2 j * ((a j : ℤ) : ℝ) + h)
        ∂(Measure.count.tilted (skGibbsEnergy N
          (β * Real.sqrt ((N : ℝ) / (N + 1))) h (skCavityDisorderEquiv N g).1))) /
      ∫ a, Real.cosh ((Real.sqrt ((N : ℝ) + 1))⁻¹ * β *
          ∑ j, (skCavityDisorderEquiv N g).2 j * ((a j : ℤ) : ℝ) + h)
        ∂(Measure.count.tilted (skGibbsEnergy N
          (β * Real.sqrt ((N : ℝ) / (N + 1))) h (skCavityDisorderEquiv N g).1)) := by
  set A : (Fin N → ℤˣ) → ℝ := skGibbsEnergy N (β * Real.sqrt ((N : ℝ) / (N + 1))) h
    (skCavityDisorderEquiv N g).1 with hA
  set L : (Fin N → ℤˣ) → ℝ := fun ρ => (Real.sqrt ((N : ℝ) + 1))⁻¹ * β *
    ∑ j, (skCavityDisorderEquiv N g).2 j * ((ρ j : ℤ) : ℝ) + h with hL
  have hE : skGibbsEnergy (N + 1) β h g = fun σ : Fin (N + 1) → ℤˣ =>
      A (fun i => σ i.castSucc) + ((σ (Fin.last N) : ℤ) : ℝ) * L (fun i => σ i.castSucc) :=
    funext fun σ => by
      rw [skGibbsEnergy_succ_cavity hN β h g σ, dotProduct_sk_beta_minus N β hN]
  rw [hE]
  exact integral_comp_castSucc_sub_integral N A L (fun ρ => ((ρ i : ℤ) : ℝ))

/-- **Cavity formula for an old magnetization, ratio form.**  In the `(N+1)`-spin SK system
`⟨σ_i⟩ = ⟨σ_i cosh L⟩_- / ⟨cosh L⟩_-` with `L ρ = (√N)⁻¹ β_- (ρ ⬝ᵥ y) + h`, in the same shape as
`integral_last_spin_eq_sinh_div_cosh`. -/
theorem integral_old_spin_eq_mul_cosh_div {N : ℕ} (hN : 0 < N) (β h : ℝ)
    (g : FinPairs (N + 1) → ℝ) (i : Fin N) :
    ∫ σ : Fin (N + 1) → ℤˣ, ((σ i.castSucc : ℤ) : ℝ)
        ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g)) =
      (∫ a, ((a i : ℤ) : ℝ) * Real.cosh (((fun j => (Real.sqrt (N : ℝ))⁻¹ *
            (β * Real.sqrt ((N : ℝ) / (N + 1)) * ((a j : ℤ) : ℝ))) ⬝ᵥ
          (skCavityDisorderEquiv N g).2) + h)
        ∂(Measure.count.tilted (skGibbsEnergy N (β * Real.sqrt ((N : ℝ) / (N + 1))) h
          (skCavityDisorderEquiv N g).1))) /
      (∫ a, Real.cosh (((fun j => (Real.sqrt (N : ℝ))⁻¹ *
            (β * Real.sqrt ((N : ℝ) / (N + 1)) * ((a j : ℤ) : ℝ))) ⬝ᵥ
          (skCavityDisorderEquiv N g).2) + h)
        ∂(Measure.count.tilted (skGibbsEnergy N (β * Real.sqrt ((N : ℝ) / (N + 1))) h
          (skCavityDisorderEquiv N g).1))) := by
  have key := sk_old_spin_deviation_eq hN β h g i
  simp only [← dotProduct_sk_beta_minus N β hN] at key
  set A := skGibbsEnergy N (β * Real.sqrt ((N : ℝ) / (N + 1))) h (skCavityDisorderEquiv N g).1
  set m := ∫ a, ((a i : ℤ) : ℝ) ∂(Measure.count.tilted A)
  set L : (Fin N → ℤˣ) → ℝ := fun a => ((fun j => (Real.sqrt (N : ℝ))⁻¹ *
    (β * Real.sqrt ((N : ℝ) / (N + 1)) * ((a j : ℤ) : ℝ))) ⬝ᵥ (skCavityDisorderEquiv N g).2) + h
  have hD : 0 < ∫ a, Real.cosh (L a) ∂(Measure.count.tilted A) :=
    lt_of_lt_of_le one_pos (one_le_integral_cosh _ L)
  have hnum : ∫ a, (((a i : ℤ) : ℝ) - m) * Real.cosh (L a) ∂(Measure.count.tilted A) =
      (∫ a, ((a i : ℤ) : ℝ) * Real.cosh (L a) ∂(Measure.count.tilted A)) -
        m * ∫ a, Real.cosh (L a) ∂(Measure.count.tilted A) := by
    simp only [sub_mul]
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul]
  rw [hnum] at key
  rw [eq_div_iff hD.ne']
  rw [eq_div_iff hD.ne'] at key
  linarith

section Symmetric

variable {N : ℕ} (b h c : ℝ)

/-- The Gaussian average of the squared Gibbs average `⟨σ̇_i cosh L_y⟩²` of the `N`-spin system is
integrable in the couplings: it is a continuous function of the Gibbs weights
(`integral_gibbs_cosh_sq_centered`). -/
theorem integrable_sk_cavity_sq (i : Fin N) :
    Integrable (fun go : FinPairs N → ℝ => ∫ y : Fin N → ℝ, (∫ a, (((a i : ℤ) : ℝ) -
            ∫ a', ((a' i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N b h go))) *
          Real.cosh (c * ∑ l, y l * ((a l : ℤ) : ℝ) + h)
            ∂(Measure.count.tilted (skGibbsEnergy N b h go))) ^ 2
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1))
      (Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  simp only [integral_gibbs_cosh_sq_centered (fun (i : Fin N) (a : Fin N → ℤˣ) => ((a i : ℤ) : ℝ))
    fun i a => Int.units_cast_sq (a i)]
  obtain ⟨hw0, hw1, hwm, -⟩ := sk_gibbsWeight_siteSymmetric b h
    (fun go a => skGibbsEnergy N b h go a) fun _ _ => rfl
  have hc (K : (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ) : Continuous fun v : (Fin N → ℤˣ) → ℝ =>
      ∑ a, ∑ a', v a * v a' * ((((a i : ℤ) : ℝ) - ∑ x, v x * ((x i : ℤ) : ℝ)) *
        (((a' i : ℤ) : ℝ) - ∑ x, v x * ((x i : ℤ) : ℝ))) * K a a' := by fun_prop
  exact integrable_comp_weights hw0 hw1 hwm (hc fun a a' => (Real.cosh (2 * h) *
    Real.exp (c ^ 2 * (N + ∑ i, ((a i : ℤ) : ℝ) * ((a' i : ℤ) : ℝ))) +
      Real.exp (c ^ 2 * (N - ∑ i, ((a i : ℤ) : ℝ) * ((a' i : ℤ) : ℝ)))) / 2)

/-- **Site symmetry of the averaged cavity deviation.**  The average of `⟨σ̇_i cosh L_y⟩²` over the
Gaussian vector `y` and the couplings does not depend on the site `i`. -/
theorem integral_sk_cavity_sq_perm (i j : Fin N) :
    ∫ go : FinPairs N → ℝ, ∫ y : Fin N → ℝ, (∫ a, (((a j : ℤ) : ℝ) -
            ∫ a', ((a' j : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N b h go))) *
          Real.cosh (c * ∑ l, y l * ((a l : ℤ) : ℝ) + h)
            ∂(Measure.count.tilted (skGibbsEnergy N b h go))) ^ 2
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) =
    ∫ go : FinPairs N → ℝ, ∫ y : Fin N → ℝ, (∫ a, (((a i : ℤ) : ℝ) -
            ∫ a', ((a' i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N b h go))) *
          Real.cosh (c * ∑ l, y l * ((a l : ℤ) : ℝ) + h)
            ∂(Measure.count.tilted (skGibbsEnergy N b h go))) ^ 2
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  simp only [integral_gibbs_cosh_sq_centered (fun (i : Fin N) (a : Fin N → ℤˣ) => ((a i : ℤ) : ℝ))
    fun i a => Int.units_cast_sq (a i)]
  obtain ⟨-, -, hwm, hsym⟩ := sk_gibbsWeight_siteSymmetric b h
    (fun go a => skGibbsEnergy N b h go a) fun _ _ => rfl
  have hact (π : Equiv.Perm (Fin N)) (k : Fin N) (a : Fin N → ℤˣ) :
      (((Equiv.arrowCongr π.symm (Equiv.refl ℤˣ) a) k : ℤ) : ℝ) = ((a (π k) : ℤ) : ℝ) := by simp
  have key := integral_sum_sum_centered_perm
    (P := Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
    (ξ := fun (k : Fin N) (a : Fin N → ℤˣ) => ((a k : ℤ) : ℝ)) hwm
    (fun π => Equiv.arrowCongr π.symm (Equiv.refl ℤˣ)) hact
    (fun a a' => (Real.cosh (2 * h) *
      Real.exp (c ^ 2 * (N + ∑ i, ((a i : ℤ) : ℝ) * ((a' i : ℤ) : ℝ))) +
        Real.exp (c ^ 2 * (N - ∑ i, ((a i : ℤ) : ℝ) * ((a' i : ℤ) : ℝ)))) / 2)
    (fun π a a' => by
      simp only [hact, Equiv.sum_comp π fun k => ((a k : ℤ) : ℝ) * ((a' k : ℤ) : ℝ)])
    hsym (Equiv.swap i j) i
  simpa only [Equiv.swap_apply_left] using key

/-- **The averaged cavity deviation at one site is of order `1/N`.**  If the field coefficient
satisfies `N c² ≤ β₀²` and the overlap moment of the `N`-spin system is at most `K' / N`, then for
every site `i` the average of `⟨σ̇_i cosh L_y⟩²` over `y` and the couplings is at most
`Λ₀ (17/2) K' / N` with `Λ₀ = β₀² e^{2β₀²} (cosh (2h) + 1) / 2`. -/
theorem integral_sk_cavity_sq_le (hN : 0 < N) {β₀ : ℝ} (hB : (N : ℝ) * c ^ 2 ≤ β₀ ^ 2) (q : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) {K' : ℝ}
    (hOM : ∫ go, overlapMoment (fun (i : Fin N) (a : Fin N → ℤˣ) => ((a i : ℤ) : ℝ))
      (skGibbsEnergy N b h go) q 1 ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
        K' / N) (i : Fin N) :
    ∫ go : FinPairs N → ℝ, ∫ y : Fin N → ℝ, (∫ a, (((a i : ℤ) : ℝ) -
            ∫ a', ((a' i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N b h go))) *
          Real.cosh (c * ∑ l, y l * ((a l : ℤ) : ℝ) + h)
            ∂(Measure.count.tilted (skGibbsEnergy N b h go))) ^ 2
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
      β₀ ^ 2 * Real.exp (2 * β₀ ^ 2) * (Real.cosh (2 * h) + 1) / 2 * (17 / 2) * (K' / N) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine le_of_mul_le_mul_left ?_ hN0
  have hΛ : (N : ℝ) * c ^ 2 * Real.exp (2 * ((N : ℝ) * c ^ 2)) * (Real.cosh (2 * h) + 1) / 2 ≤
      β₀ ^ 2 * Real.exp (2 * β₀ ^ 2) * (Real.cosh (2 * h) + 1) / 2 := by gcongr
  -- sum over the sites
  have hall := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) =>
    integral_sk_cavity_sq_perm b h c i j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hall
  rw [← integral_finsetSum _ fun j _ => integrable_sk_cavity_sq b h c j] at hall
  rw [← hall]
  refine (integral_mono (integrable_finsetSum _ fun j _ => integrable_sk_cavity_sq b h c j)
    ((integrable_overlapMoment_skGibbsEnergy N b h q 1).const_mul _) fun go =>
      (sum_integral_gibbs_cosh_sq_le (fun (i : Fin N) (a : Fin N → ℤˣ) => ((a i : ℤ) : ℝ))
        (fun i a => Int.units_cast_sq (a i)) hN (skGibbsEnergy N b h go) c h q hq)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ hN0.le)
    (by norm_num)) hOM (integral_nonneg fun go => integral_nonneg fun τ =>
      (even_two_mul 1).pow_nonneg _) (by positivity)).trans_eq (by ring)

end Symmetric

/-- The mean square of `⟨σ_i⟩ - ⟨σ_i⟩_-` is at most that of the numerator `⟨σ̇_i cosh L⟩_-` of the
cavity formula: the denominator `⟨cosh L⟩_-` is at least `1`, and the couplings of the
`(N+1)`-spin system split into the old couplings and the couplings `y` of the new spin. -/
theorem integral_sq_sk_old_spin_deviation_le {N : ℕ} (hN : 0 < N) (β h : ℝ) (i : Fin N) :
    ∫ g : FinPairs (N + 1) → ℝ,
        ((∫ σ : Fin (N + 1) → ℤˣ, ((σ i.castSucc : ℤ) : ℝ)
            ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g))) -
          ∫ a, ((a i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N
            (β * Real.sqrt ((N : ℝ) / (N + 1))) h (skCavityDisorderEquiv N g).1))) ^ 2
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤
      ∫ go : FinPairs N → ℝ, ∫ y : Fin N → ℝ, (∫ a, (((a i : ℤ) : ℝ) -
            ∫ a', ((a' i : ℤ) : ℝ) ∂(Measure.count.tilted
              (skGibbsEnergy N (β * Real.sqrt ((N : ℝ) / (N + 1))) h go))) *
          Real.cosh ((Real.sqrt ((N : ℝ) + 1))⁻¹ * β * ∑ l, y l * ((a l : ℤ) : ℝ) + h)
            ∂(Measure.count.tilted
              (skGibbsEnergy N (β * Real.sqrt ((N : ℝ) / (N + 1))) h go))) ^ 2
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  simp only [sk_old_spin_deviation_eq hN]
  let μ (go : FinPairs N → ℝ) : Measure (Fin N → ℤˣ) :=
    Measure.count.tilted (skGibbsEnergy N (β * Real.sqrt ((N : ℝ) / (N + 1))) h go)
  let L (y : Fin N → ℝ) (a : Fin N → ℤˣ) : ℝ :=
    (Real.sqrt ((N : ℝ) + 1))⁻¹ * β * ∑ j, y j * ((a j : ℤ) : ℝ) + h
  let F (v : (FinPairs N → ℝ) × (Fin N → ℝ)) : ℝ :=
    ((∫ a, (((a i : ℤ) : ℝ) - ∫ a', ((a' i : ℤ) : ℝ) ∂(μ v.1)) * Real.cosh (L v.2 a) ∂(μ v.1)) /
      ∫ a, Real.cosh (L v.2 a) ∂(μ v.1)) ^ 2
  refine ((measurePreserving_skCavityDisorderEquiv N).integral_comp' F).trans_le
    ((integral_prod_le_integral_integral_of_nonneg fun v => sq_nonneg _).trans
      (integral_mono_of_nonneg (ae_of_all _ fun go => integral_nonneg fun y => sq_nonneg _)
        (integrable_sk_cavity_sq _ h _ i) (ae_of_all _ fun go =>
          integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
            (integrable_sq_integral_gibbs_cosh
              (fun (j : Fin N) (a : Fin N → ℤˣ) => ((a j : ℤ) : ℝ)) _ _ h _)
            (ae_of_all _ fun y => sq_div_le_sq_of_one_le (one_le_integral_cosh _ _)))))

/-- **Talagrand, Lemma 1.7.4, Eq. (1.186).**  For `4 β₀² < 1` and `h` there is `K` such that for all
`|β| ≤ β₀`, `N ≥ 1` and every old site `i < N`,
`𝔼 (⟨σ_i⟩ - ⟨σ_i⟩_-)² ≤ K / (N+1)`, where `⟨·⟩` is the Gibbs measure of the `(N+1)`-spin system and
`⟨·⟩_-` that of the first `N` spins with the old couplings at `β_- = β √(N/(N+1))`.  The old
couplings are the first component of `skCavityDisorderEquiv N g`. -/
theorem sk_old_spin_cavity_approx (β₀ : ℝ) (hβ₀' : 4 * β₀ ^ 2 < 1) (h : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, |β| ≤ β₀ → ∀ N : ℕ, 0 < N → ∀ i : Fin N,
      ∫ g : FinPairs (N + 1) → ℝ,
        ((∫ σ : Fin (N + 1) → ℤˣ, ((σ i.castSucc : ℤ) : ℝ)
            ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g))) -
          ∫ a, ((a i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N
            (β * Real.sqrt ((N : ℝ) / (N + 1))) h (skCavityDisorderEquiv N g).1))) ^ 2
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨K', hK'0, hK'⟩ := sk_overlap_moment_le_of_exp_unif β₀ hβ₀' 1
  set Λ₀ : ℝ := β₀ ^ 2 * Real.exp (2 * β₀ ^ 2) * (Real.cosh (2 * h) + 1) / 2 with hΛ₀
  refine ⟨17 * Λ₀ * K' + 1, by positivity, fun β hβ N hN i => ?_⟩
  have hs : Real.sqrt ((N : ℝ) / (N + 1)) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hβm : |β * Real.sqrt ((N : ℝ) / (N + 1))| ≤ β₀ := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc _ ≤ |β| * 1 := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      _ ≤ β₀ := by rw [mul_one]; exact hβ
  have hb2 : (β * Real.sqrt ((N : ℝ) / (N + 1))) ^ 2 ≤ β₀ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hβm 2
  have hB : (N : ℝ) * ((Real.sqrt ((N : ℝ) + 1))⁻¹ * β) ^ 2 ≤ β₀ ^ 2 := by
    have hsq : ((Real.sqrt ((N : ℝ) + 1))⁻¹ * β) ^ 2 = β ^ 2 / ((N : ℝ) + 1) := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hsq]
    have hβ2 : β ^ 2 ≤ β₀ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hβ 2
    calc (N : ℝ) * (β ^ 2 / ((N : ℝ) + 1)) = β ^ 2 * ((N : ℝ) / ((N : ℝ) + 1)) := by ring
      _ ≤ β ^ 2 * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (by linarith)) (sq_nonneg _)
      _ ≤ β₀ ^ 2 := by rw [mul_one]; exact hβ2
  obtain ⟨q, hqI, hq⟩ := exists_fixedPoint (β * Real.sqrt ((N : ℝ) / (N + 1))) h
  have hOM : ∫ go, overlapMoment (fun (j : Fin N) (a : Fin N → ℤˣ) => ((a j : ℤ) : ℝ))
      (skGibbsEnergy N (β * Real.sqrt ((N : ℝ) / (N + 1))) h go) q 1
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤ K' / N := by
    have := hK' _ h q hq.symm hb2 N hN
    rw [pow_one] at this
    exact this
  refine (integral_sq_sk_old_spin_deviation_le hN β h i).trans
    ((integral_sk_cavity_sq_le _ h _ hN hB q hqI hOM i).trans ?_)
  rw [← hΛ₀]
  have h1 : K' / N ≤ 2 * K' / ((N : ℝ) + 1) := by
    simpa using div_pow_le_two_pow_mul_div_succ_pow hN 1 hK'0.le
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end SpinGlasses
