/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.UnitVectorField
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AverageLipschitz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapProdFiberLaw
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPointPositive
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPointResidual
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKLastSpinApprox
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKOldSpinCavity
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Energy
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKGaussianFluctuation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapConcentration.SKOverlapConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The last spin is a function of an independent standard Gaussian (Talagrand, Lemma 1.7.6)

For `|β| ≤ β₀`, `4 β₀² < 1` and a fixed point `q = 𝔼 tanh²(β √q z + h)` there is a standard
Gaussian `z`, a measurable function of the couplings of the `(N+1)`-spin system and independent
of the couplings of the first `N` spins, with
`𝔼 (⟨σ_{N+1}⟩ - tanh(β √q z + h))² ≤ K / (N+1)` (`SpinGlasses.sk_last_spin_gaussian_approx`).

The Gaussian is the renormalized cavity field `z = A⁻¹ ∑ y_i ⟨σ_i⟩_-`, `A² = ∑ ⟨σ_i⟩_-²`.  The
model-independent part (`exists_independent_gaussian_projection`) is stated for any measurable
vector `m` of the old couplings and any measure preserving split of the disorder.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Lemma 1.7.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace SpinGlasses

section Projection

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {N : ℕ}

omit [IsProbabilityMeasure P] in
/-- **A standard Gaussian independent of the old couplings.**  Let the disorder of `Ω` split
measure-preservingly (`e`) into old couplings `ω'` and an independent standard Gaussian vector
`y ∈ ℝ^N`, and let `m` be a measurable vector of the old couplings.  Then
`Z (ω', y) = u(ω') ⬝ᵥ y` with the unit direction `u = m / ‖m‖` is, for every `ω'`, a standard
Gaussian in `y`, so `Z ∘ e` is a standard Gaussian independent of the old couplings; and for all
`c, t` the `y`-average `𝔼_y (c m ⬝ᵥ y - t Z)² = (c ‖m‖ - t)²` (the first step of Talagrand's
Eq. (1.188)). -/
theorem exists_independent_gaussian_projection (hN : 0 < N)
    {e : Ω → Ω' × (Fin N → ℝ)}
    (he : MeasurePreserving e P (P'.prod (Measure.pi fun _ : Fin N => gaussianReal 0 1)))
    {m : Ω' → Fin N → ℝ} (hm : ∀ i, Measurable fun ω' => m ω' i) :
    ∃ Z : Ω' × (Fin N → ℝ) → ℝ, Measurable Z ∧
      IndepFun (fun ω => Z (e ω)) (fun ω => (e ω).1) P ∧
      P.map (fun ω => Z (e ω)) = gaussianReal 0 1 ∧
      (∀ (c t : ℝ) (ω' : Ω'),
        Integrable (fun y : Fin N → ℝ => (c * (m ω' ⬝ᵥ y) - t * Z (ω', y)) ^ 2)
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ∧
      ∀ (c t : ℝ) (ω' : Ω'), ∫ y : Fin N → ℝ, (c * (m ω' ⬝ᵥ y) - t * Z (ω', y)) ^ 2
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) =
          (c * Real.sqrt (m ω' ⬝ᵥ m ω') - t) ^ 2 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨u, hu, hu1, hmu⟩ := exists_measurable_unit_field hm
  have hZ : Measurable fun w : Ω' × (Fin N → ℝ) => u w.1 ⬝ᵥ w.2 :=
    ((measurable_pi_iff.2 hu).comp measurable_fst).dotProduct measurable_snd
  have hfib : ∀ ω' : Ω', (Measure.pi fun _ : Fin N => gaussianReal 0 1).map
      (fun y => u ω' ⬝ᵥ y) = gaussianReal 0 1 := fun ω' =>
    map_dotProduct_pi_gaussianReal_of_dotProduct_self (hu1 ω')
  obtain ⟨hind, hlaw⟩ := indepFun_fst_comp_of_measurePreserving he hZ (ae_of_all _ hfib)
  have hlin : ∀ (c t : ℝ) (ω' : Ω') (y : Fin N → ℝ),
      c * (m ω' ⬝ᵥ y) - t * (u ω' ⬝ᵥ y) =
        (c * Real.sqrt (m ω' ⬝ᵥ m ω') - t) * (u ω' ⬝ᵥ y) := fun c t ω' y => by
    conv_lhs => rw [hmu ω']
    simp only [smul_dotProduct, smul_eq_mul]
    ring
  refine ⟨fun w => u w.1 ⬝ᵥ w.2, hZ, hind.symm, hlaw, fun c t ω' => ?_, fun c t ω' => ?_⟩
  · simp_rw [hlin]
    exact ((memLp_dotProduct_pi_gaussianReal (u ω')).integrable_sq.const_mul
      ((c * Real.sqrt (m ω' ⬝ᵥ m ω') - t) ^ 2)).congr
      (Filter.Eventually.of_forall fun y => by simp [mul_pow])
  · simp_rw [hlin, mul_pow, sq (u ω' ⬝ᵥ _)]
    rw [integral_const_mul, integral_dotProduct_mul_dotProduct_pi_gaussianReal, hu1, mul_one]

end Projection

section Algebra

/-- **Recentering the overlap** with the fixed-point shift: if `|q - q_-| ≤ ε ≤ 1`, `q ∈ [0, 1]`
then `(q - (1 - ε) R)² ≤ 4 (R - q_-)² + 6 ε²`. -/
theorem sq_sub_mul_le {q qm R ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hqm : |q - qm| ≤ ε) : (q - (1 - ε) * R) ^ 2 ≤ 4 * (R - qm) ^ 2 + 6 * ε ^ 2 := by
  have hd : (q - qm) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hqm 2
  have h1 : (q - R) ^ 2 ≤ 2 * (R - qm) ^ 2 + 2 * ε ^ 2 := by
    nlinarith [sq_nonneg ((qm - R) - (q - qm))]
  have h2 : ((1 - ε) * (q - R)) ^ 2 ≤ (q - R) ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by linarith) (by linarith))
  have h3 : (ε * q) ^ 2 ≤ ε ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hq.1 hq.2)
  have h4 : q - (1 - ε) * R = (1 - ε) * (q - R) + ε * q := by ring
  rw [h4]
  nlinarith [sq_nonneg ((1 - ε) * (q - R) - ε * q)]

end Algebra

/-- With no external field, a spin has Gibbs mean zero (the Hamiltonian is even). -/
theorem integral_spin_eq_zero_of_field_zero (N : ℕ) (β : ℝ) (g : FinPairs N → ℝ) (i : Fin N) :
    ∫ σ : Fin N → ℤˣ, ((σ i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N β 0 g)) = 0 := by
  have hE : ∀ σ : Fin N → ℤˣ, skGibbsEnergy N β 0 g (-σ) = skGibbsEnergy N β 0 g σ :=
    fun σ => by simp [skGibbsEnergy]
  have h := integral_count_tilted_equiv (Equiv.neg (Fin N → ℤˣ)) (skGibbsEnergy N β 0 g)
    (fun σ => ((σ i : ℤ) : ℝ))
  have hf : (fun a : Fin N → ℤˣ => skGibbsEnergy N β 0 g (Equiv.neg (Fin N → ℤˣ) a)) =
      skGibbsEnergy N β 0 g := funext fun a => hE a
  rw [hf] at h
  simp only [Equiv.neg_apply, Pi.neg_apply, Units.val_neg, Int.cast_neg, integral_neg] at h
  linarith

/-- **The fixed point of the cavity system** (Lemma 1.7.5 in the `(N+1)`-spin indexing).  For
`2 β² ≤ 1` and a fixed point `q` at `β`, the `N`-spin system at
`β_- = β √(N/(N+1))` has a fixed point `q_-` with `|q - q_-| ≤ 1/(N+1)`. -/
theorem exists_fixedPoint_cavity {β : ℝ} (h q : ℝ) (hβ : 2 * β ^ 2 ≤ 1)
    (hq : ∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q)
    {N : ℕ} :
    ∃ qm : ℝ, qm ∈ Set.Icc (0 : ℝ) 1 ∧
      ∫ x : ℝ, Real.tanh (β * Real.sqrt ((N : ℝ) / (N + 1)) * Real.sqrt qm * x + h) ^ 2
        ∂(gaussianReal 0 1) = qm ∧ |q - qm| ≤ 1 / ((N : ℝ) + 1) := by
  obtain ⟨qm, hqmI, hqm⟩ := exists_fixedPoint (β * Real.sqrt ((N : ℝ) / (N + 1))) h
  refine ⟨qm, hqmI, hqm.symm, ?_⟩
  have := sk_fixed_point_shift_le (Nat.succ_pos N) hβ hq (by
    rw [one_sub_inv_succ_eq_div]; exact hqm.symm)
  simpa using this

/-- A Gibbs mean of a spin of the SK system is measurable in the couplings. -/
theorem measurable_integral_spin_skGibbsEnergy (N : ℕ) (β h : ℝ) (i : Fin N) :
    Measurable fun g : FinPairs N → ℝ =>
      ∫ σ : Fin N → ℤˣ, ((σ i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N β h g)) :=
  measurable_integral_count_tilted (fun g a => skGibbsEnergy N β h g a)
    (measurable_skGibbsEnergy N β h) _

/-- **The renormalization defect of the old magnetizations** (Eq. (1.189)).  With
`⟨σ_i⟩_-` the Gibbs means of the `N`-spin system at `β_- = β √(N/(N+1))`, the quantity
`q - (N+1)⁻¹ ∑_i ⟨σ_i⟩_-²` has a second moment of at most `K / (N+1)`; `q` is a fixed point at `β`
and `K` depends on `β₀` only, not on `h`. The sum has `N` terms, so it is `N/(N+1)` times the mean
overlap of the `N`-spin system. -/
theorem sk_old_overlap_dev_bound (β₀ : ℝ) (hβ₀' : 4 * β₀ ^ 2 < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ β h : ℝ, |β| ≤ β₀ → ∀ q : ℝ,
      (∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q) →
      ∀ N : ℕ, 0 < N →
        Integrable (fun g : FinPairs N → ℝ => (q - ((N : ℝ) + 1)⁻¹ *
          ∑ i : Fin N, (∫ b, ((b i : ℤ) : ℝ) ∂(Measure.count.tilted
            (skGibbsEnergy N (β * Real.sqrt ((N : ℝ) / (N + 1))) h g))) ^ 2) ^ 2)
          (Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ∧
        ∫ g : FinPairs N → ℝ, (q - ((N : ℝ) + 1)⁻¹ *
          ∑ i : Fin N, (∫ b, ((b i : ℤ) : ℝ) ∂(Measure.count.tilted
            (skGibbsEnergy N (β * Real.sqrt ((N : ℝ) / (N + 1))) h g))) ^ 2) ^ 2
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨K', hK'0, hK'⟩ := sk_overlap_moment_le_of_exp_unif β₀ hβ₀' 1
  refine ⟨8 * K' + 6, by positivity, fun β h hβ q hq N hN => ?_⟩
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hβ2 : β ^ 2 ≤ β₀ ^ 2 := sq_le_sq.2 (hβ.trans (le_abs_self _))
  have hε : ((N : ℝ) + 1)⁻¹ = (1 - 1 / ((N : ℝ) + 1)) * (N : ℝ)⁻¹ := by field_simp; ring
  have hε1 : 1 / ((N : ℝ) + 1) ≤ 1 := (div_le_one hN1).2 (by linarith)
  obtain ⟨qm, -, hqm, hshift⟩ := exists_fixedPoint_cavity (N := N) h q
    (by linarith only [hβ₀', hβ2, sq_nonneg β]) hq
  have hbm2 : (β * Real.sqrt ((N : ℝ) / (N + 1))) ^ 2 ≤ β₀ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (mul_le_of_le_one_right (sq_nonneg _) ((div_le_one hN1).2 (by linarith))).trans hβ2
  have hOM := (hK' _ h qm hqm hbm2 N hN).trans (div_pow_le_two_pow_mul_div_succ_pow hN 1 hK'0.le)
  have hint := (integrable_overlapMoment_skGibbsEnergy N
    (β * Real.sqrt ((N : ℝ) / (N + 1))) h qm 1).const_mul 4
  have hpt : ∀ g : FinPairs N → ℝ, (q - ((N : ℝ) + 1)⁻¹ *
      ∑ i : Fin N, (∫ b, ((b i : ℤ) : ℝ) ∂(Measure.count.tilted
        (skGibbsEnergy N (β * Real.sqrt ((N : ℝ) / (N + 1))) h g))) ^ 2) ^ 2 ≤
      4 * overlapMoment (fun (j : Fin N) (a : Fin N → ℤˣ) => ((a j : ℤ) : ℝ))
        (skGibbsEnergy N (β * Real.sqrt ((N : ℝ) / (N + 1))) h g) qm 1 +
          6 * (1 / ((N : ℝ) + 1)) ^ 2 := fun g => by
    rw [hε, mul_assoc]
    refine (sq_sub_mul_le (by positivity) hε1 (fixedPoint_mem_Icc hq) hshift).trans ?_
    gcongr
    exact sq_meanOverlap_sub_le_overlapMoment _ _ _
  refine ⟨(hint.add (integrable_const _)).mono' (Measurable.aestronglyMeasurable ?_)
    (ae_of_all _ fun g => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpt g)), ?_⟩
  · exact (((Finset.measurable_sum _ fun i _ => (measurable_integral_spin_skGibbsEnergy N _ h
      i).pow_const 2).const_mul _).const_sub q).pow_const 2
  refine (integral_mono_of_nonneg (ae_of_all _ fun g => sq_nonneg _)
    (hint.add (integrable_const _)) (ae_of_all _ hpt)).trans ?_
  rw [integral_add' hint (integrable_const _)]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  calc _ ≤ 4 * (2 ^ 1 * K' / ((N : ℝ) + 1) ^ 1) + 6 * (1 / ((N : ℝ) + 1)) := by
        gcongr
        exacts [hOM, pow_le_of_le_one (by positivity) hε1 two_ne_zero]
    _ = (8 * K' + 6) / ((N : ℝ) + 1) := by ring

/-- The square of a difference of two measurable functions bounded by `1` is integrable. -/
theorem integrable_sq_sub_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha1 : ∀ ω, |a ω| ≤ 1) (hb1 : ∀ ω, |b ω| ≤ 1) :
    Integrable (fun ω => (a ω - b ω) ^ 2) μ :=
  integrable_sq_of_abs_le (ha.sub hb).aestronglyMeasurable (C := 2) fun ω =>
    (abs_sub _ _).trans (by linarith [ha1 ω, hb1 ω])

/-- **A Gaussian with a perturbed variance under `tanh`.** Suppose that the mean square distance of
`U` to `√q Z` is `(a - √q)²`, as for two centred Gaussian variables with the same direction and with
standard deviations `a` and `√q`. Then
`𝔼 (tanh(β U + h) - tanh(β √q Z + h))² ≤ β² (q - a²)² / q`. -/
theorem integral_sq_tanh_sub_tanh_le {Y : Type*} [MeasurableSpace Y] {Q : Measure Y}
    {U Z : Y → ℝ} {a q : ℝ} (hq : 0 < q) (ha : 0 ≤ a)
    (hi : Integrable (fun y => (U y - √q * Z y) ^ 2) Q)
    (hint : ∫ y, (U y - √q * Z y) ^ 2 ∂Q = (a - √q) ^ 2) (β h : ℝ) :
    ∫ y, (Real.tanh (β * U y + h) - Real.tanh (β * √q * Z y + h)) ^ 2 ∂Q ≤
      β ^ 2 * ((q - a ^ 2) ^ 2 / q) := by
  have hlin : ∀ y, (β * U y + h - (β * √q * Z y + h)) ^ 2 = β ^ 2 * (U y - √q * Z y) ^ 2 :=
    fun y => by ring
  have hL := Real.lipschitzWith_tanh.integral_dist_comp_pow_le 2 (P := Q)
    (X := fun y => β * U y + h) (Y := fun y => β * √q * Z y + h)
    (by simpa only [Real.dist_eq, sq_abs, hlin] using hi.const_mul _)
  simp only [Real.dist_eq, sq_abs, hlin, integral_const_mul, hint, NNReal.coe_one, one_pow,
    one_mul] at hL
  refine hL.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg β))
  rw [← neg_sub, neg_sq]
  exact Real.sq_sqrt_sub_le hq ha

/-- **The cavity field against the renormalized Gaussian** (Eq. (1.188) and what follows).
Let `m_i = ⟨σ_i⟩_-` be the old magnetizations at `β_- = β √(N/(N+1))`, and `y` the couplings of the
last spin. There is a standard Gaussian `z`, a measurable function of the couplings which is
independent of the couplings among the first `N` spins, with
`𝔼 (tanh(β (N+1)^{-1/2} m ⬝ᵥ y + h) - tanh(β √q z + h))² ≤ K / (N+1)`, where `K` depends on `β₀`
and `h` only. For `h = 0` both terms vanish. -/
theorem sk_cavity_tanh_gaussian_sub_le (β₀ : ℝ) (hβ₀' : 4 * β₀ ^ 2 < 1) (h : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, |β| ≤ β₀ → ∀ q : ℝ,
      (∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q) →
      ∀ N : ℕ, 0 < N → ∃ z : (FinPairs (N + 1) → ℝ) → ℝ, Measurable z ∧
        (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1).map z = gaussianReal 0 1 ∧
        IndepFun z (fun g => (skCavityDisorderEquiv N g).1)
          (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ∧
        ∫ g : FinPairs (N + 1) → ℝ, (Real.tanh ((Real.sqrt ((N : ℝ) + 1))⁻¹ * β *
            ∑ i : Fin N, (skCavityDisorderEquiv N g).2 i *
              ∫ b, ((b i : ℤ) : ℝ) ∂(Measure.count.tilted
                (skGibbsEnergy N (β * Real.sqrt ((N : ℝ) / (N + 1))) h
                  (skCavityDisorderEquiv N g).1)) + h) -
          Real.tanh (β * Real.sqrt q * z g + h)) ^ 2
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨K₂, hK₂0, hK₂⟩ := sk_old_overlap_dev_bound β₀ hβ₀'
  set qmin : ℝ := (Real.sinh (2 * |h|) / (Real.cosh (2 * h) + Real.exp (2 * β₀ ^ 2))) ^ 2 with hqmin
  refine ⟨β₀ ^ 2 / qmin * K₂ + 1, by positivity, fun β hβ q hq N hN => ?_⟩
  have hβ2 : β ^ 2 ≤ β₀ ^ 2 := sq_le_sq.2 (hβ.trans (le_abs_self _))
  obtain ⟨hDint, hDle⟩ := hK₂ β h hβ q hq N hN
  have hmm := measurable_integral_spin_skGibbsEnergy N (β * Real.sqrt ((N : ℝ) / (N + 1))) h
  obtain ⟨m, hm⟩ : ∃ m : (FinPairs N → ℝ) → Fin N → ℝ, ∀ g i, ∫ b, ((b i : ℤ) : ℝ)
      ∂(Measure.count.tilted (skGibbsEnergy N (β * Real.sqrt ((N : ℝ) / (N + 1))) h g)) = m g i :=
    ⟨_, fun _ _ => rfl⟩
  simp only [hm] at hDint hDle hmm ⊢
  obtain ⟨Z, hZ, hind, hlaw, hZi, hZint⟩ := exists_independent_gaussian_projection hN
    (measurePreserving_skCavityDisorderEquiv N) hmm
  refine ⟨fun g => Z (skCavityDisorderEquiv N g), hZ.comp (skCavityDisorderEquiv N).measurable,
    hlaw, hind, ?_⟩
  rcases eq_or_ne h 0 with rfl | hh
  · have hq0 : q = 0 := (fixedPoint_zero_field_iff ((sq_le_one_iff_abs_le_one β).1 (by
      linarith only [hβ2, hβ₀', sq_nonneg β₀]))).1 (by simpa only [add_zero] using hq)
    exact le_of_eq_of_le (by simp [hq0, ← hm, integral_spin_eq_zero_of_field_zero])
      (by positivity : (0 : ℝ) ≤ _)
  have hqmin0 : 0 < qmin := by
    have := Real.sinh_pos_iff.2 (mul_pos two_pos (abs_pos.2 hh))
    positivity
  have hqle : qmin ≤ q := fixedPoint_lower_bound hβ2 hq
  set c : ℝ := (Real.sqrt ((N : ℝ) + 1))⁻¹ with hc
  -- the average over the couplings of the last spin, for fixed old couplings
  have hpt : ∀ g : FinPairs N → ℝ, ∫ y : Fin N → ℝ, (Real.tanh (c * β * ∑ i, y i * m g i + h) -
        Real.tanh (β * √q * Z (g, y) + h)) ^ 2 ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ≤
      β₀ ^ 2 / qmin * (q - ((N : ℝ) + 1)⁻¹ * ∑ i, m g i ^ 2) ^ 2 := fun g => by
      have hA : (c * √(m g ⬝ᵥ m g)) ^ 2 = ((N : ℝ) + 1)⁻¹ * ∑ i, m g i ^ 2 := by
        have hc2 : c ^ 2 = ((N : ℝ) + 1)⁻¹ := by rw [hc, inv_pow, Real.sq_sqrt (by positivity)]
        simp only [dotProduct, ← sq]
        rw [mul_pow, hc2, Real.sq_sqrt (by positivity)]
      have hlin : ∀ y : Fin N → ℝ, c * β * ∑ i, y i * m g i = β * (c * (m g ⬝ᵥ y)) := fun y => by
        simp only [dotProduct, mul_comm (m g _)]; ring
      simp only [hlin, ← hA]
      refine (integral_sq_tanh_sub_tanh_le (hqmin0.trans_le hqle) (by positivity)
        (hZi c (√q) g) (hZint c (√q) g) β h).trans ?_
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul hβ2 (div_le_div_of_nonneg_left (sq_nonneg _) hqmin0 hqle)
        (div_nonneg (sq_nonneg _) (hqmin0.le.trans hqle)) (sq_nonneg _)
  calc _ = _ := (measurePreserving_skCavityDisorderEquiv N).integral_comp' fun w =>
          (Real.tanh (c * β * ∑ i, w.2 i * m w.1 i + h) - Real.tanh (β * √q * Z w + h)) ^ 2
    _ ≤ _ := integral_prod_le_integral_integral_of_nonneg fun w => sq_nonneg _
    _ ≤ _ := integral_mono_of_nonneg
          (ae_of_all _ fun g => integral_nonneg fun y => sq_nonneg _)
          (hDint.const_mul (β₀ ^ 2 / qmin)) (ae_of_all _ hpt)
    _ ≤ _ := by
        rw [integral_const_mul, add_div, mul_div_assoc]
        exact (mul_le_mul_of_nonneg_left hDle (by positivity)).trans
          (le_add_of_nonneg_right (by positivity))

/-- **Lemma 1.7.6 (Talagrand).**  Let `|β| ≤ β₀`, `4 β₀² < 1` and let `q` solve the fixed-point
equation (1.74).  For the `(N+1)`-spin SK system there is a standard Gaussian `z`, a measurable
function of all couplings that is independent of the couplings among the first `N` spins, with
`𝔼 (⟨σ_{N+1}⟩ - tanh(β z √q + h))² ≤ K / (N+1)`.  The constant `K` depends on `β₀` and `h` only
(it degenerates as `h → 0`, as the book remarks); for `h = 0` one has `q = 0` and the bound is
trivial.  Here `⟨σ_{N+1}⟩` is the Gibbs mean of the last spin. -/
theorem sk_last_spin_gaussian_approx (β₀ : ℝ) (hβ₀' : 4 * β₀ ^ 2 < 1) (h : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, |β| ≤ β₀ → ∀ q : ℝ,
      (∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q) →
      ∀ N : ℕ, 0 < N → ∃ z : (FinPairs (N + 1) → ℝ) → ℝ, Measurable z ∧
        (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1).map z = gaussianReal 0 1 ∧
        IndepFun z (fun g => (skCavityDisorderEquiv N g).1)
          (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ∧
        ∫ g : FinPairs (N + 1) → ℝ,
          (∫ σ, ((σ (Fin.last N) : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g)) -
            Real.tanh (β * Real.sqrt q * z g + h)) ^ 2
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := sk_last_spin_tanh_approx β₀ hβ₀' h
  obtain ⟨K₂, hK₂0, hK₂⟩ := sk_cavity_tanh_gaussian_sub_le β₀ hβ₀' h
  refine ⟨2 * K₁ + 2 * K₂, by positivity, fun β hβ q hq N hN => ?_⟩
  obtain ⟨z, hz, hlaw, hind, hle⟩ := hK₂ β hβ q hq N hN
  have hT : Measurable fun g : FinPairs (N + 1) → ℝ => Real.tanh ((Real.sqrt ((N : ℝ) + 1))⁻¹ * β *
      ∑ i : Fin N, (skCavityDisorderEquiv N g).2 i * ∫ b, ((b i : ℤ) : ℝ)
        ∂(Measure.count.tilted (skGibbsEnergy N (β * Real.sqrt ((N : ℝ) / (N + 1))) h
          (skCavityDisorderEquiv N g).1)) + h) := by
    have he := (skCavityDisorderEquiv N).measurable
    exact Real.continuous_tanh.measurable.comp (((Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp he.snd).mul
        ((measurable_integral_spin_skGibbsEnergy N _ h i).comp he.fst)).const_mul _).add_const h)
  refine ⟨z, hz, hlaw, hind, (integral_sq_sub_le_two_mul_add
    (integrable_sq_sub_of_abs_le (measurable_integral_spin_skGibbsEnergy (N + 1) β h (Fin.last N))
      hT (fun _ => abs_integral_spin_le_one _ _) fun _ => (Real.abs_tanh_lt_one _).le)
    (integrable_sq_sub_of_abs_le hT (by fun_prop) (fun _ => (Real.abs_tanh_lt_one _).le)
      fun _ => (Real.abs_tanh_lt_one _).le)).trans ?_⟩
  rw [add_div, mul_div_assoc, mul_div_assoc]
  gcongr
  exact hK₁ β hβ N hN

end SpinGlasses
