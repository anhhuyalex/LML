/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSnoc
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AverageLipschitz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityParameters
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKLastSpinGaussian
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.SiteSymmetry
public import Mathlib.Data.Fin.Tuple.Embedding
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Energy
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKOldSpinCavity
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The local magnetizations are asymptotically i.i.d. (Talagrand, Theorem 1.7.1)

For `4 β² < 1` and `n` fixed, the Gibbs means `⟨σ_i⟩`, `i < n`, of the `N`-spin SK system are close
in `L²`, up to `K/N`, to `tanh(β √q z_i + h)` for i.i.d. standard Gaussians `z_i` that are
measurable functions of the couplings (`SpinGlasses.sk_local_magnetizations_gaussian`).

The proof is the book's induction on `n`, run in the uniform-in-`β` form (1.190). The step
(`SpinGlasses.sk_local_magnetizations_step`) uses Eq. (1.186), Lemma 1.7.6 and the fixed-point shift
at `β_- = β √(N/(N+1))`; the last spin is the additional site. A permutation of the sites then gives
the statement for every choice of `n` distinct sites. The permutation has to move the Gaussian
vector as well, which is done by composing it with the measure preserving relabelling of the
couplings.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Theorem 1.7.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

/-- **Site exchange for Gibbs means, explicit form.**  Relabelling the couplings by
`g ∘ (pairPerm π).symm` relabels the Gibbs means of the spins: `⟨σ_i⟩_{g ∘ (pairPerm π).symm} =
⟨σ_{π⁻¹ i}⟩_g`. -/
theorem integral_spin_comp_pairPerm (M : ℕ) (β h : ℝ) (π : Equiv.Perm (Fin M))
    (g : FinPairs M → ℝ) (i : Fin M) :
    ∫ σ : Fin M → ℤˣ, ((σ i : ℤ) : ℝ)
        ∂(Measure.count.tilted (skGibbsEnergy M β h (g ∘ (pairPerm π).symm))) =
      ∫ σ : Fin M → ℤˣ, ((σ (π.symm i) : ℤ) : ℝ)
        ∂(Measure.count.tilted (skGibbsEnergy M β h g)) := by
  simp only [integral_count_tilted_smul, smul_eq_mul]
  simp_rw [gibbsWeight_comp_pairPerm β h π (skGibbsEnergy M β h) (fun _ _ => rfl) g]
  have := Equiv.sum_comp (Equiv.arrowCongr π.symm (Equiv.refl ℤˣ))
    (fun τ : Fin M → ℤˣ => Real.exp (skGibbsEnergy M β h g τ) /
      (∑ b, Real.exp (skGibbsEnergy M β h g b)) * ((τ (π.symm i) : ℤ) : ℝ))
  rw [← this]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp

/-- **Site exchange for Gibbs means.**  For every relabelling `π` of the sites there is a measure
preserving map `φ` of the couplings with `⟨σ_i⟩_{φ g} = ⟨σ_{π⁻¹ i}⟩_g`. -/
theorem exists_sk_site_exchange (M : ℕ) (β h : ℝ) (π : Equiv.Perm (Fin M)) :
    ∃ φ : (FinPairs M → ℝ) → (FinPairs M → ℝ),
      MeasurePreserving φ (Measure.pi fun _ : FinPairs M => gaussianReal 0 1)
        (Measure.pi fun _ : FinPairs M => gaussianReal 0 1) ∧
      ∀ (g : FinPairs M → ℝ) (i : Fin M),
        ∫ σ : Fin M → ℤˣ, ((σ i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy M β h (φ g))) =
          ∫ σ : Fin M → ℤˣ, ((σ (π.symm i) : ℤ) : ℝ)
            ∂(Measure.count.tilted (skGibbsEnergy M β h g)) :=
  ⟨fun g => g ∘ (pairPerm π).symm,
    measurePreserving_comp_equiv_symm (gaussianReal 0 1) (pairPerm π),
    integral_spin_comp_pairPerm M β h π⟩

/-- **An old site.**  Let `⟨σ_i⟩_-` be the Gibbs mean of a spin of the `N`-spin system at
`β_- = β √(N/(N+1))`, and let `z` be a function of the couplings of this system with the standard
Gaussian law. If `⟨σ_i⟩_-` is close in mean square to `tanh (β_- √q_- z + h)`, then the Gibbs mean
`⟨σ_i⟩` in the `(N+1)`-spin system at `β` is close to `tanh (β √q z + h)`, with an additional error
of order `1/N`, whenever `|q - q_-| ≤ 1/(N+1)`. -/
theorem sk_old_spin_gaussian_approx (β₀ : ℝ) (hβ₀' : 4 * β₀ ^ 2 < 1) (h : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, |β| ≤ β₀ → ∀ q qm : ℝ, q ≤ 1 → ∀ N : ℕ, 0 < N →
      |q - qm| ≤ 1 / ((N : ℝ) + 1) → ∀ (i : Fin N) (z : (FinPairs N → ℝ) → ℝ), Measurable z →
      (Measure.pi fun _ : FinPairs N => gaussianReal 0 1).map z = gaussianReal 0 1 →
      ∫ g : FinPairs (N + 1) → ℝ,
          (∫ σ : Fin (N + 1) → ℤˣ, ((σ i.castSucc : ℤ) : ℝ)
              ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g)) -
            Real.tanh (β * Real.sqrt q * z (skCavityDisorderEquiv N g).1 + h)) ^ 2
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤
        K / ((N : ℝ) + 1) + 4 * ∫ g : FinPairs N → ℝ,
          (∫ σ : Fin N → ℤˣ, ((σ i : ℤ) : ℝ) ∂(Measure.count.tilted
              (skGibbsEnergy N (β * Real.sqrt ((N : ℝ) / (N + 1))) h g)) -
            Real.tanh (β * Real.sqrt ((N : ℝ) / (N + 1)) * Real.sqrt qm * z g + h)) ^ 2
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  obtain ⟨K, hK0, hK⟩ := sk_old_spin_cavity_approx β₀ hβ₀' h
  refine ⟨2 * K + 4, by positivity, fun β hβ q qm hq1 N hN hshift i z hz hzl => ?_⟩
  set bm : ℝ := β * Real.sqrt ((N : ℝ) / (N + 1)) with hbm
  have hfst : MeasurePreserving (fun g : FinPairs (N + 1) → ℝ => (skCavityDisorderEquiv N g).1)
      (Measure.pi fun _ => gaussianReal 0 1) (Measure.pi fun _ => gaussianReal 0 1) :=
    measurePreserving_fst.comp (measurePreserving_skCavityDisorderEquiv N)
  have hX := measurable_integral_spin_skGibbsEnergy N bm h i
  have hT : ∀ a : ℝ, Measurable fun g => Real.tanh (a * z g + h) := fun a => by fun_prop
  have hT1 : ∀ x : ℝ, |Real.tanh x| ≤ 1 := fun x => (Real.abs_tanh_lt_one x).le
  -- replace `⟨σ_i⟩` by `⟨σ_i⟩_-`, and then `β_- √q_-` by `β √q`
  have h1 := integral_sq_sub_le_two_mul_add
    (integrable_sq_sub_of_abs_le (measurable_integral_spin_skGibbsEnergy (N + 1) β h i.castSucc)
      (hX.comp hfst.measurable) (fun _ => abs_integral_spin_le_one _ _)
      fun _ => abs_integral_spin_le_one _ _)
    (integrable_sq_sub_of_abs_le (μ := Measure.pi fun _ => gaussianReal 0 1)
      (hX.comp hfst.measurable) ((hT (β * √q)).comp hfst.measurable)
      (fun _ => abs_integral_spin_le_one _ _) fun _ => hT1 _)
  have h2 := integral_sq_sub_le_two_mul_add
    (integrable_sq_sub_of_abs_le (μ := Measure.pi fun _ => gaussianReal 0 1) hX (hT (bm * √qm))
      (fun _ => abs_integral_spin_le_one _ _) fun _ => hT1 _)
    (integrable_sq_sub_of_abs_le (hT (bm * √qm)) (hT (β * √q)) (fun _ => hT1 _) fun _ => hT1 _)
  have h3 := hfst.integral_comp_of_aestronglyMeasurable
    ((hX.sub (hT (β * √q))).pow_const 2).aestronglyMeasurable
  have h4 : ∫ g, (Real.tanh (bm * √qm * z g + h) - Real.tanh (β * √q * z g + h)) ^ 2
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤ 1 / ((N : ℝ) + 1) := by
    have hlin : ∀ x : ℝ, (bm * √qm * x + h - (β * √q * x + h)) ^ 2 =
        (bm * √qm - β * √q) ^ 2 * x ^ 2 := fun x => by ring
    have hL := Real.lipschitzWith_tanh.integral_dist_comp_pow_le 2 (P := gaussianReal 0 1)
      (X := fun x => bm * √qm * x + h) (Y := fun x => β * √q * x + h) (by
        simpa only [Real.dist_eq, sq_abs, hlin, id_eq] using
          (memLp_id_gaussianReal 2).integrable_sq.const_mul _)
    simp only [Real.dist_eq, sq_abs, hlin, integral_const_mul, integral_sq_gaussianReal_zero_one,
      NNReal.coe_one, one_pow, one_mul, mul_one] at hL
    rw [← hzl, integral_map hz.aemeasurable (by fun_prop)] at hL
    exact hL.trans (sq_cavity_param_le
      (by linarith only [hβ₀', sq_le_sq.2 (hβ.trans (le_abs_self _))]) hq1 hshift)
  have h5 := hK β hβ N hN i
  simp only [Function.comp_def, Pi.sub_apply] at h1 h3
  rw [h3] at h1
  have h6 : (2 * K + 4) / ((N : ℝ) + 1) = 2 * (K / (N + 1)) + 4 * (1 / (N + 1)) := by ring
  linarith

/-- **The induction step of Theorem 1.7.1.**  Let `z` be a vector of `n` functions of the couplings
of the `N`-spin system with the i.i.d. standard Gaussian law, and `s` a choice of `n` sites. Then
there is such a vector `z'` of length `n + 1` for the `(N+1)`-spin system, where the last spin is
the additional site. The sum of the mean square errors `𝔼 (⟨σ_i⟩ - tanh (β √q z_i + h))²` grows at
most by the factor `4` and an additional term of order `1/N`. -/
theorem sk_local_magnetizations_step (β₀ : ℝ) (hβ₀' : 4 * β₀ ^ 2 < 1) (h : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, |β| ≤ β₀ → ∀ q qm : ℝ,
      (∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q) →
      ∀ N : ℕ, 0 < N → |q - qm| ≤ 1 / ((N : ℝ) + 1) → ∀ (n : ℕ) (s : Fin n → Fin N)
        (z : (FinPairs N → ℝ) → Fin n → ℝ), Measurable z →
      (Measure.pi fun _ : FinPairs N => gaussianReal 0 1).map z =
        Measure.pi (fun _ : Fin n => gaussianReal 0 1) →
      ∃ z' : (FinPairs (N + 1) → ℝ) → Fin (n + 1) → ℝ, Measurable z' ∧
        (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1).map z' =
          Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1) ∧
        ∑ i : Fin (n + 1), ∫ g : FinPairs (N + 1) → ℝ,
          (∫ σ : Fin (N + 1) → ℤˣ,
              ((σ (Fin.snoc (α := fun _ => Fin (N + 1)) (Fin.castSucc ∘ s) (Fin.last N) i) : ℤ) : ℝ)
              ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g)) -
            Real.tanh (β * Real.sqrt q * z' g i + h)) ^ 2
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤
        (n + 1) * K / ((N : ℝ) + 1) + 4 * ∑ i : Fin n, ∫ g : FinPairs N → ℝ,
          (∫ σ : Fin N → ℤˣ, ((σ (s i) : ℤ) : ℝ) ∂(Measure.count.tilted
              (skGibbsEnergy N (β * Real.sqrt ((N : ℝ) / (N + 1))) h g)) -
            Real.tanh (β * Real.sqrt ((N : ℝ) / (N + 1)) * Real.sqrt qm * z g i + h)) ^ 2
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := sk_old_spin_gaussian_approx β₀ hβ₀' h
  obtain ⟨K₂, hK₂0, hK₂⟩ := sk_last_spin_gaussian_approx β₀ hβ₀' h
  refine ⟨K₁ + K₂, by positivity, fun β hβ q qm hq N hN hshift n s z hz hzl => ?_⟩
  obtain ⟨w, hw, hwl, hwi, hwb⟩ := hK₂ β hβ q hq N hN
  have hfst : MeasurePreserving (fun g : FinPairs (N + 1) → ℝ => (skCavityDisorderEquiv N g).1)
      (Measure.pi fun _ => gaussianReal 0 1) (Measure.pi fun _ => gaussianReal 0 1) :=
    measurePreserving_fst.comp (measurePreserving_skCavityDisorderEquiv N)
  have hz' := hz.comp hfst.measurable
  refine ⟨fun g => (MeasurableEquiv.finSuccProd ℝ n).symm (z (skCavityDisorderEquiv N g).1, w g),
    (MeasurableEquiv.measurable _).comp (hz'.prodMk hw),
    map_finSuccProd_symm_eq_pi hz' hw (hwi.symm.comp hz measurable_id)
      ((Measure.map_map hz hfst.measurable).symm.trans (by rw [hfst.map_eq, hzl])) hwl, ?_⟩
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply,
    MeasurableEquiv.finSuccProd_symm_apply]
  refine (add_le_add (Finset.sum_le_sum fun i _ => hK₁ β hβ q qm (fixedPoint_mem_Icc hq).2 N hN
    hshift (s i) (fun g => z g i) ((measurable_pi_apply i).comp hz)
    (Measure.map_apply_eq_of_map_eq_pi (μ := fun _ : Fin n => gaussianReal 0 1) hz hzl i))
    hwb).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hK₁n : 0 ≤ K₁ / ((N : ℝ) + 1) := by positivity
  have hK₂n : 0 ≤ n * (K₂ / ((N : ℝ) + 1)) := by positivity
  have hsplit : (n + 1) * (K₁ + K₂) / ((N : ℝ) + 1) = n * (K₁ / (N + 1)) + K₁ / (N + 1) +
    n * (K₂ / (N + 1)) + K₂ / (N + 1) := by ring
  linarith

/-- **Theorem 1.7.1, uniform form (1.190).**  Let `4 β₀² < 1`, `h ∈ ℝ` and `n ∈ ℕ`.  There is `K`
(depending on `n, β₀, h` only) such that for all `|β| ≤ β₀`, every solution `q` of
`q = 𝔼 tanh²(β √q z + h)`, every `N > n` and every choice `s` of `n` distinct sites there is a
measurable function `z : (FinPairs N → ℝ) → (Fin n → ℝ)` of the couplings with the i.i.d. standard
Gaussian law and `∑_{i<n} 𝔼(⟨σ_{s i}⟩ - tanh(β z_i √q + h))² ≤ K / N`. -/
theorem sk_local_magnetizations_uniform (β₀ : ℝ) (hβ₀' : 4 * β₀ ^ 2 < 1) (h : ℝ) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, |β| ≤ β₀ → ∀ q : ℝ,
      (∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q) →
      ∀ N : ℕ, n < N → ∀ s : Fin n ↪ Fin N, ∃ z : (FinPairs N → ℝ) → Fin n → ℝ, Measurable z ∧
        (Measure.pi fun _ : FinPairs N => gaussianReal 0 1).map z =
          Measure.pi (fun _ : Fin n => gaussianReal 0 1) ∧
        ∑ i : Fin n, ∫ g : FinPairs N → ℝ,
          (∫ σ : Fin N → ℤˣ, ((σ (s i) : ℤ) : ℝ)
              ∂(Measure.count.tilted (skGibbsEnergy N β h g)) -
            Real.tanh (β * Real.sqrt q * z g i + h)) ^ 2
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤ K / N := by
  induction n with
  | zero =>
    refine ⟨1, one_pos, fun β _ q _ N hN s => ⟨fun _ i => i.elim0, measurable_const, ?_, ?_⟩⟩
    · rw [Measure.pi_of_empty (μ := fun _ : Fin 0 => gaussianReal 0 1), Measure.map_const,
        measure_univ, one_smul]
      congr 1
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      positivity
  | succ n ihn =>
    obtain ⟨Kn, hKn0, ih⟩ := ihn
    obtain ⟨K, hK0, hK⟩ := sk_local_magnetizations_step β₀ hβ₀' h
    refine ⟨(n + 1) * K + 8 * Kn, by positivity, fun β hβ q hq N' hN' s => ?_⟩
    obtain ⟨N, rfl⟩ : ∃ N, N' = N + 1 := ⟨N' - 1, by omega⟩
    have hN : 0 < N := by omega
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    obtain ⟨qm, -, hqm, hshift⟩ := exists_fixedPoint_cavity (N := N) h q
      (by nlinarith only [hβ₀', sq_le_sq.2 (hβ.trans (le_abs_self _))]) hq
    have hβm : |β * Real.sqrt ((N : ℝ) / (N + 1))| ≤ β₀ := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg β)
        (Real.sqrt_le_one.2 ((div_le_one hN1).2 (by linarith)))).trans hβ
    obtain ⟨z, hz, hzl, hzb⟩ := ih _ hβm qm hqm N (by omega) (Fin.castLEEmb (by omega))
    obtain ⟨z', hz', hzl', hzb'⟩ := hK β hβ q qm hq N hN hshift n _ z hz hzl
    -- a permutation of the sites carries the given sites to the first `n` sites and the last one
    obtain ⟨π, hπ⟩ := (Equiv.Perm.isMultiplyPretransitive (Fin (N + 1)) (n + 1)).exists_smul_eq s
      (Fin.Embedding.snoc ((Fin.castLEEmb (by omega : n ≤ N)).trans Fin.castSuccEmb)
        (a := Fin.last N) fun ⟨_, hi⟩ => Fin.castSucc_ne_last _ hi)
    obtain ⟨φ, hφ, hφm⟩ := exists_sk_site_exchange (N + 1) β h π
    refine ⟨z' ∘ φ, hz'.comp hφ.measurable, by
      rw [← Measure.map_map hz' hφ.measurable, hφ.map_eq, hzl'], ?_⟩
    have hterm := fun i => hφ.integral_comp_of_aestronglyMeasurable (((
      measurable_integral_spin_skGibbsEnergy (N + 1) β h (π (s i))).sub
        (Real.continuous_tanh.measurable.comp ((((measurable_pi_apply i).comp hz').const_mul
          (β * √q)).add_const h))).pow_const 2).aestronglyMeasurable
    simp only [Pi.sub_apply, Function.comp_apply, hφm, Equiv.symm_apply_apply] at hterm ⊢
    have hKn := div_pow_le_two_pow_mul_div_succ_pow hN 1 hKn0.le
    calc _ = _ := Finset.sum_congr rfl fun i _ =>
          (hterm i).trans (by rw [show π (s i) = _ from DFunLike.congr_fun hπ i]; rfl)
      _ ≤ (n + 1) * K / ((N : ℝ) + 1) + 4 * (2 ^ 1 * Kn / ((N : ℝ) + 1) ^ 1) :=
          hzb'.trans (by gcongr; exact hzb.trans (by simpa using hKn))
      _ = _ := by push_cast; ring

/-- **Theorem 1.7.1 (Talagrand).**  Let `4 β² < 1`, `h ∈ ℝ`, `n ∈ ℕ` and `q` a
solution of `q = 𝔼 tanh²(β √q z + h)`.  There is `K` (depending on `n, β, h` only) such that for
every `N > n` there are measurable functions `z_i` of the couplings, independent standard Gaussians,
with `∑_{i<n} 𝔼(⟨σ_i⟩ - tanh(β z_i √q + h))² ≤ K / N`. -/
theorem sk_local_magnetizations_gaussian (β : ℝ) (hβ : 4 * β ^ 2 < 1) (h q : ℝ)
    (hq : ∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (hN : n < N), ∃ z : (FinPairs N → ℝ) → Fin n → ℝ,
      Measurable z ∧
      iIndepFun (fun (i : Fin n) (g : FinPairs N → ℝ) => z g i)
        (Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ∧
      (∀ i : Fin n, (Measure.pi fun _ : FinPairs N => gaussianReal 0 1).map
        (fun g => z g i) = gaussianReal 0 1) ∧
      ∑ i : Fin n, ∫ g : FinPairs N → ℝ,
        (∫ σ : Fin N → ℤˣ, ((σ (Fin.castLE hN.le i) : ℤ) : ℝ)
            ∂(Measure.count.tilted (skGibbsEnergy N β h g)) -
          Real.tanh (β * Real.sqrt q * z g i + h)) ^ 2
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤ K / N := by
  obtain ⟨K, hK0, hK⟩ := sk_local_magnetizations_uniform |β| (by rwa [sq_abs]) h n
  refine ⟨K, hK0, fun N hN => ?_⟩
  obtain ⟨z, hz, hl, hs⟩ := hK β le_rfl q hq N hN (Fin.castLEEmb hN.le)
  have hmarg : ∀ i : Fin n, (Measure.pi fun _ : FinPairs N => gaussianReal 0 1).map
      (fun g => z g i) = gaussianReal 0 1 := fun i =>
    Measure.map_apply_eq_of_map_eq_pi (μ := fun _ : Fin n => gaussianReal 0 1) hz hl i
  refine ⟨z, hz, ?_, hmarg, hs⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map (f := fun (i : Fin n) (g : FinPairs N → ℝ) => z g i)
    (fun i => ((measurable_pi_apply i).comp hz).aemeasurable)]
  simp_rw [hmarg]
  exact hl

end SpinGlasses
