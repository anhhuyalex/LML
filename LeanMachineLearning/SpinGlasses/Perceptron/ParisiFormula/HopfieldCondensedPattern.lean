/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MemLpDotProduct
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawUniversality
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticUniformField
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherIntegrableUpperBound
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The Hopfield model with one pattern of signs: a lower bound at every temperature and load

The energy of the Hopfield model is `∑ₐ b (N^{-1/2} σ · xₐ)² / 2` with independent patterns `xₐ`.
If the pattern `x₀` has the entries `±1`, then its term is `N b R² / 2`, where `R` is the overlap of
`σ` with `x₀`. The other patterns are independent of `x₀`. Their terms are at least the bounded
functions `min (b y² / 2) K`, and for these the entries can be replaced by Gaussian variables. So
the free energy is at least the one of a Hopfield model with Gaussian patterns and the additional
energy `N b R² / 2`, whose limit `P` is known for every `b` and every load `α > 0`.

The number `P` is also the supremum over the fields `h` of `Q h - h² / (2 b)`, where `Q h` is the
limit of the free energy for Gaussian patterns in the uniform field `h`, and the fields
`h ∈ [-b, b]` are sufficient. This follows from `b s² / 2 = max_h (h s - h² / (2 b))`.

The case `Q 0 ≤ P` says that a pattern of signs does not decrease the limit in comparison with
Gaussian patterns.

## Main results

* `SpinGlasses.le_integral_perceptronFreeEnergy_of_forall_overlap`: the comparison for finite `N`,
  for every activation function.
* `SpinGlasses.eventually_sub_le_integral_perceptronFreeEnergy_half_mul_sq`: the lower bound `P` for
  the lower limit of the mean free energy per spin.
* `SpinGlasses.isLUB_image_sub_sq_div_iSup_teacherParisiValue`: the formula for `P` with one uniform
  field.
* `SpinGlasses.exists_forall_eventually_sub_le_integral_rademacher`: the lower bound for random
  signs in terms of the limits in a uniform field.

## References

* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306, Corollary 1.5, Eq. (1.16): for random signs the limit is equal to
  the supremum over `h ∈ [0, b]`. This file proves that it is a lower bound, for more general laws
  of the entries. The proof here is different; no source was found for it. The upper bound is in
  `HopfieldBoundedPatternLimit.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti.Probability
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {f g : ℝ → ℝ} {b α κ : ℝ}

/-- The field of a pattern of signs is `√N` times the overlap with it. -/
theorem patternField_units_eq_sqrt_mul_overlap {N : ℕ} (τ σ : Fin N → ℤˣ) :
    patternField[N, σ, fun i => ((τ i : ℤ) : ℝ)] = √(N : ℝ) * overlap[N, τ, σ] := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (√(N : ℝ))⁻¹ = √(N : ℝ) * (N : ℝ)⁻¹ by
    field_simp; rw [Real.sq_sqrt hN0.le]]
  ring

/-- **A pattern of signs as an energy of the overlap.** Let the pattern `x₀` have entries in
`{-1, 1}`, and let the patterns be independent with laws `ρ a`. Let `g ≤ f`. Suppose that for every
configuration `τ` the mean free energy of the other patterns with the activation `g` and the
additional energy `f (√N R)`, where `R` is the overlap with `τ`, is at least `c`. Then the mean free
energy of all patterns with the activation `f` is at least `c`. The energies have to be
integrable. -/
theorem le_integral_perceptronFreeEnergy_of_forall_overlap {N m : ℕ}
    {ρ : Fin (m + 1) → Measure (Fin N → ℝ)} [∀ a, IsProbabilityMeasure (ρ a)]
    (h1 : ∀ᵐ y ∂ρ 0, ∀ i, |y i| = 1) (hgf : ∀ y, g y ≤ f y)
    (hf : ∀ a (σ : Fin N → ℤˣ), Integrable (fun y => f patternField[N, σ, y]) (ρ a))
    (hg : ∀ a (σ : Fin N → ℤˣ), Integrable (fun y => g patternField[N, σ, y]) (ρ a)) {c : ℝ}
    (hc : ∀ τ : Fin N → ℤˣ, c ≤ ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
      Real.exp (f (√(N : ℝ) * overlap[N, τ, σ]) + ∑ a, g patternField[N, σ, x a]))
        ∂(Measure.pi fun a : Fin m => ρ a.succ)) :
    c ≤ ∫ x, perceptronFreeEnergy f x ∂(Measure.pi ρ) := by
  have hmp := Measure.measurePreserving_finCons_succ ρ
  have hi : Integrable (fun x => perceptronFreeEnergy f x) (Measure.pi ρ) :=
    integrable_isingPatternFreeEnergy (U := fun σ y => f patternField[N, σ, y]) fun a σ => hf a σ
  have hi' : Integrable (fun p : (Fin N → ℝ) × (Fin m → Fin N → ℝ) =>
      perceptronFreeEnergy f (Fin.cons p.1 p.2 : Fin (m + 1) → Fin N → ℝ))
        ((ρ 0).prod (Measure.pi fun a : Fin m => ρ a.succ)) := hmp.integrable_comp_of_integrable hi
  rw [← hmp.integral_comp_of_aestronglyMeasurable hi.aestronglyMeasurable]
  refine le_of_le_of_eq ?_ (integral_prod _ hi').symm
  refine le_of_eq_of_le (by simp) (integral_mono_ae (integrable_const c) hi'.integral_prod_left ?_)
  filter_upwards [h1, hi'.prod_right_ae] with y hy hiy
  obtain ⟨τ, rfl⟩ : ∃ τ : Fin N → ℤˣ, (fun i => ((τ i : ℤ) : ℝ)) = y := by
    refine ⟨fun i => if y i = 1 then 1 else -1, funext fun i => ?_⟩
    rcases (abs_eq zero_le_one).1 (hy i) with h | h <;> norm_num [h]
  refine (hc τ).trans (integral_mono ?_ hiy fun x => ?_)
  · simp only [log_inv_two_pow_mul_sum_exp]
    exact integrable_log_sum_exp fun σ => (integrable_const _).add ((integrable_const _).add
      (integrable_finsetSum _ fun a _ =>
        (measurePreserving_eval (fun a : Fin m => ρ a.succ) a).integrable_comp_of_integrable
          (hg a.succ σ)))
  · simp only [perceptronFreeEnergy_eq_log_sum_exp, log_inv_two_pow_mul_sum_exp, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, patternField_units_eq_sqrt_mul_overlap]
    exact Finset.log_sum_exp_mono fun σ _ => add_le_add_right
      (add_le_add_right (Finset.sum_le_sum fun a _ => hgf _) _) _

variable {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)]

/-- The truncated quadratic function is bounded. -/
theorem abs_min_half_mul_sq_le (hb : 0 ≤ b) (K y : ℝ) : |min (b / 2 * y ^ 2) K| ≤ |K| := by
  have h : 0 ≤ b / 2 * y ^ 2 := by positivity
  exact abs_le.2 ⟨le_min ((neg_nonpos.2 (abs_nonneg K)).trans h) (neg_abs_le K),
    (min_le_right _ _).trans (le_abs_self K)⟩

/-- **The truncated model with an energy of the overlap, for patterns of a general law.** The mean
free energies per spin converge to the same limit as for Gaussian patterns, for all configurations
`τ N`. -/
theorem tendsto_integral_log_sum_exp_add_overlap_of_moments {K : ℝ} {e : ℝ → ℝ}
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ) (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0)
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1) (hf : Measurable f) (hK : ∀ y, |f y| ≤ K)
    (hc : ∀ᵐ y ∂gaussianReal 0 1, ContinuousAt f y) (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (he : ContinuousOn e (Icc (-1) 1))
    (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (N * e overlap[N, τ N, σ] + ∑ a, f patternField[N, σ, x a]))
          ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop
      (𝓝 (⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ()) (fun _ _ => f) α s
        + e s))) := by
  have hi : Integrable f (gaussianReal 0 1) :=
    .of_bound hf.aestronglyMeasurable K (ae_of_all _ hK)
  have hie : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1) :=
    .of_bound (by fun_prop) (Real.exp K) (.of_forall fun y => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (abs_le.1 (hK y)).2)
  -- the limit of the means for Gaussian patterns
  have hG : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
      Real.exp (N * e overlap[N, τ N, σ] + ∑ a, f patternField[N, σ, x a])) ∂patternLaw[M N, N])
      atTop (𝓝 (⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ()) (fun _ _ => f) α s
        + e s))) := by
    simp only [← integral_const_mul]
    refine tendsto_integral_of_tendsto_integral_norm_sub (.of_forall fun N => ?_)
      (tendsto_integral_abs_log_sum_exp_add_overlap_sub_of_integrable hf hi hie hα hM he τ)
    simp only [log_inv_two_pow_mul_sum_exp]
    exact (integrable_log_sum_exp fun σ => (integrable_const _).add ((integrable_const _).add
      (integrable_finsetSum _ fun a _ => .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) K
        (ae_of_all _ fun _ => hK _)))).const_mul _
  -- the comparison with Gaussian patterns, without the types
  have hU := tendsto_integral_log_sum_exp_add_sub_gaussian (ν := Measure.dirac ())
    (f := fun _ => f) h3 hκ h1 h2 (hf.comp measurable_snd) (fun _ => hK) (ae_of_all _ fun _ => hc)
    (hM.eventually_le_const (lt_add_one α))
    fun N σ => -Real.log (2 ^ N) + N * e overlap[N, τ N, σ]
  have hT (N : ℕ) (ρ : Fin (M N) → Measure (Fin N → ℝ)) [∀ a, IsProbabilityMeasure (ρ a)] :
      ∫ x, Real.log (∑ σ, Real.exp (-Real.log (2 ^ N) + N * e overlap[N, τ N, σ] +
        ∑ a, typedEnergy[N, fun _ : Unit => f] σ (x a)))
          ∂(Measure.pi fun a => (Measure.dirac ()).prod (ρ a)) =
      ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (N * e overlap[N, τ N, σ] +
        ∑ a, f patternField[N, σ, x a])) ∂(Measure.pi ρ) := by
    simp only [log_inv_two_pow_mul_sum_exp, ← add_assoc]
    exact (measurePreserving_snd_pi_prod ρ).integral_comp_of_aestronglyMeasurable
      (g := fun x => Real.log (∑ σ : Fin N → ℤˣ, Real.exp (-Real.log (2 ^ N) +
        N * e overlap[N, τ N, σ] + ∑ a, f patternField[N, σ, x a])))
      (Measurable.aestronglyMeasurable (by fun_prop))
  simp only [hT] at hU
  simpa using hU.add hG

/-- **The lower bound by one pattern of signs, at every temperature and load.** Let `b ≥ 0`, and let
`P` be the limit as `K → ∞` of the suprema over `s ∈ (-1, 1)` of the variational value at the
overlap `s` for the activation `min (b y² / 2) K`, plus `b s² / 2`. Let the entries of the patterns
be independent with mean `0`, variance `1` and third absolute moments at most `κ`, and let the
entries of the first pattern be `±1`. If `M N / N → α > 0`, then for every `ε > 0` the mean free
energy per spin of the Hopfield model is at least `P - ε` for all large `N`. -/
theorem eventually_sub_le_integral_perceptronFreeEnergy_half_mul_sq (hb : 0 ≤ b) {P : ℝ}
    (hP : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + b / 2 * (s : ℝ) ^ 2)) atTop (𝓝 P))
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ) (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0)
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1) (hs : ∀ N i, ∀ᵐ x ∂μ N 0 i, |x| = 1) (hα : 0 < α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, P - ε ≤ (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a)) := by
  obtain ⟨K, hK⟩ := (hP.eventually_const_lt (sub_lt_self P (half_pos hε))).exists
  -- the means of the truncated model without the first pattern, for the energy of the overlap
  let F (k N : ℕ) (τ : Fin N → ℤˣ) : ℝ := ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
    Real.exp (N * (b / 2 * overlap[N, τ, σ] ^ 2) +
      ∑ a, min (b / 2 * patternField[N, σ, x a] ^ 2) K))
      ∂(Measure.pi fun a : Fin (k - 1) => Measure.pi (μ N (a + 1)))
  choose τ hτ using fun N => Finite.exists_min (F (M N) N)
  have hM' : Tendsto (fun N : ℕ => ((M N - 1 : ℕ) : ℝ) / N) atTop (𝓝 α) := by
    have h := hM.sub (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hM.eventually_const_lt hα] with N hN
    have hM0 : 1 ≤ M N := Nat.one_le_iff_ne_zero.2 fun h => by simp [h] at hN
    rw [Nat.cast_sub hM0, Nat.cast_one, sub_div, one_div]
  have hlim := tendsto_integral_log_sum_exp_add_overlap_of_moments
    (μ := fun N a i => μ N (a + 1) i) (f := fun y => min (b / 2 * y ^ 2) K)
    (e := fun s => b / 2 * s ^ 2) (fun N a i => h3 N _ i) (fun N a i => hκ N _ i)
    (fun N a i => h1 N _ i) (fun N a i => h2 N _ i) (by fun_prop) (abs_min_half_mul_sq_le hb K)
    (ae_of_all _ fun y => by fun_prop) hα hM' (by fun_prop) τ
  filter_upwards [hlim.eventually_const_lt hK, hM.eventually_const_lt hα,
    eventually_ne_atTop 0] with N hN hMN hN0
  have key (k : ℕ) (hk : k ≠ 0) (hmin : ∀ σ, F k N (τ N) ≤ F k N σ) :
      F k N (τ N) ≤ ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
        ∂(Measure.pi fun a : Fin k => Measure.pi (μ N a)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hsq (a : ℕ) (σ : Fin N → ℤˣ) :
        Integrable (fun y => patternField[N, σ, y] ^ 2) (Measure.pi (μ N a)) :=
      (memLp_dotProduct_pi (fun i => (memLp_two_iff_integrable_sq (by fun_prop)).2
        (integrable_of_integral_eq_one (h2 N a i))) _).integrable_sq
    refine le_integral_perceptronFreeEnergy_of_forall_overlap
      (ρ := fun a => Measure.pi (μ N a)) (g := fun y => min (b / 2 * y ^ 2) K)
      (Measure.ae_pi_of_ae (p := fun _ y => |y| = 1) (hs N)) (fun _ => min_le_left _ _)
      (fun a σ => (hsq a σ).const_mul _)
      (fun a σ => ((hsq a σ).const_mul _).inf (integrable_const K))
      fun σ => (hmin σ).trans_eq ?_
    have e (r : ℝ) : N * (b / 2 * r ^ 2) = b / 2 * (√(N : ℝ) * r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt N.cast_nonneg]
      ring
    simp only [F, e]
    rfl
  have hN' : P - ε / 2 < (N : ℝ)⁻¹ * F (M N) N (τ N) := hN
  linarith [mul_le_mul_of_nonneg_left (key (M N) (fun h => by simp [h] at hMN) (hτ N))
    (inv_nonneg.2 (N.cast_nonneg (α := ℝ)))]

/-- The suprema of the variational values plus a continuous function are finite. -/
private theorem bddAbove_range_add (hb : 0 ≤ b) (K : ℝ) {e : ℝ → ℝ} (he : Continuous e) :
    BddAbove (range fun s : Ioo (-1 : ℝ) 1 => teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + e s) :=
  bddAbove_range_teacherParisiValue_add (C := Real.nnabs K) (by fun_prop)
    (fun _ _ y => abs_min_half_mul_sq_le hb K y) he.continuousOn α

/-- The supremum over the overlaps of the variational value for `min (b y² / 2) K` plus a continuous
function is nondecreasing in the level `K` of the truncation. -/
theorem monotone_iSup_teacherParisiValue_min_half_mul_sq_add (hb : 0 ≤ b) (hα : 0 ≤ α) {e : ℝ → ℝ}
    (he : Continuous e) :
    Monotone fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + e s) :=
  fun K K' hKK' => ciSup_mono (bddAbove_range_add hb K' he)
    fun s => add_le_add_left (teacherParisiValue_le_teacherParisiValue
      (.of_abs_le (B := |K|) (by fun_prop) fun _ _ => abs_min_half_mul_sq_le hb K _)
      (.of_abs_le (B := |K'|) (by fun_prop) fun _ _ => abs_min_half_mul_sq_le hb K' _)
      (fun _ _ _ => min_le_min_left _ hKK') s.property hα) _

/-- The variational value at the overlap `s` for the activation `min (b y² / 2) K` plus `e s` is at
most the limit as `K → ∞` of the suprema over `s`. -/
theorem teacherParisiValue_min_half_mul_sq_add_le (hb : 0 ≤ b) (hα : 0 ≤ α) {e : ℝ → ℝ}
    (he : Continuous e) {P : ℝ}
    (hP : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + e s)) atTop (𝓝 P)) (K : ℝ) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) :
    teacherParisiValue (Measure.dirac ()) (fun _ _ y => min (b / 2 * y ^ 2) K) α s + e s ≤ P :=
  (le_ciSup (bddAbove_range_add hb K he) ⟨s, hs⟩).trans
    ((monotone_iSup_teacherParisiValue_min_half_mul_sq_add hb hα he).ge_of_tendsto hP K)

/-- **Every uniform field gives a lower bound:** if `P` is the limit for the energy `b s² / 2` of
the overlap and `Q` is the limit for the energy `h s`, then `Q - h² / (2 b) ≤ P`. -/
theorem sub_sq_div_le_of_tendsto_iSup_teacherParisiValue (hb : 0 < b) (h : ℝ) {P Q : ℝ}
    (hP : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + b / 2 * (s : ℝ) ^ 2)) atTop (𝓝 P))
    (hQ : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + h * s)) atTop (𝓝 Q)) :
    Q - h ^ 2 / (2 * b) ≤ P := by
  have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  refine le_of_tendsto_of_tendsto' (hQ.sub_const _) hP fun K => ?_
  refine sub_le_iff_le_add.2 (ciSup_le fun s => ?_)
  have e : b / 2 * (s : ℝ) ^ 2 + h ^ 2 / (2 * b) - h * s = (b * s - h) ^ 2 / (2 * b) := by
    field_simp; ring
  linarith [le_ciSup (bddAbove_range_add (α := α) hb.le K (e := fun s => b / 2 * s ^ 2)
    (by fun_prop)) s, div_nonneg (sq_nonneg (b * s - h)) (by positivity : 0 ≤ 2 * b)]

/-- **The formula with one uniform field.** Let `b > 0`. Let `Q h` be the limit as `K → ∞` of the
suprema over the mean spin `s ∈ (-1, 1)` of the variational value for `min (b y² / 2) K` plus `h s`,
and let `P` be the limit of the suprema with `b s² / 2` in the place of `h s`. Then `P` is the
supremum of `Q h - h² / (2 b)` over all fields `h ∈ [-b, b]`. -/
theorem isLUB_image_sub_sq_div_iSup_teacherParisiValue (hb : 0 < b) (hα : 0 ≤ α) {P : ℝ}
    {Q : ℝ → ℝ}
    (hP : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + b / 2 * (s : ℝ) ^ 2)) atTop (𝓝 P))
    (hQ : ∀ h, Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + h * s)) atTop (𝓝 (Q h))) :
    IsLUB ((fun h => Q h - h ^ 2 / (2 * b)) '' Icc (-b) b) P := by
  have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  constructor
  · rintro _ ⟨h, -, rfl⟩
    exact sub_sq_div_le_of_tendsto_iSup_teacherParisiValue hb h hP (hQ h)
  · intro B hB
    refine le_of_tendsto' hP fun K => ciSup_le fun s => ?_
    have hmem : b * (s : ℝ) ∈ Icc (-b) b :=
      ⟨by nlinarith [s.property.1], by nlinarith [s.property.2]⟩
    have h2 := teacherParisiValue_min_half_mul_sq_add_le hb.le hα (e := fun s' => b * (s : ℝ) * s')
      (by fun_prop) (hQ (b * s)) K s.property
    have h3 : Q (b * s) - (b * s) ^ 2 / (2 * b) ≤ B := hB (mem_image_of_mem _ hmem)
    have e : (b * (s : ℝ)) ^ 2 / (2 * b) = b / 2 * (s : ℝ) ^ 2 := by field_simp
    have e' : b * (s : ℝ) * s = 2 * (b / 2 * (s : ℝ) ^ 2) := by ring
    linarith

/-- **The lower bound of Ali, Boursier, Chen, Ho, Issa and Mourrat for random signs** (Eq. (1.16)).
Let `b > 0` and `α > 0`. For every field `h` the free energy per spin of the Hopfield model with
Gaussian patterns in the uniform field `h` has a limit `Q h`. For patterns of independent random
signs without a field, the mean free energy per spin is at least `Q h - h² / (2 b) - ε` for all
large `N`, for every `h` and every `ε > 0`. -/
theorem exists_forall_eventually_sub_le_integral_rademacher (hb : 0 < b) (hα : 0 < α) :
    ∃ Q : ℝ → ℝ, ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) → ∀ h : ℝ,
      Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
          Real.exp (h * ∑ i, ((σ i : ℤ) : ℝ) + ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) - Q h|
        ∂patternLaw[M N, N]) atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ N : ℕ in atTop, Q h - h ^ 2 / (2 * b) - ε ≤
        (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
          ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => rademacherMeasure) := by
  choose Q hQ hlim using fun h : ℝ =>
    exists_tendsto_integral_abs_log_sum_exp_add_uniform_field_half_mul_sq_sub b h hα
  obtain ⟨P, hP, -⟩ := exists_tendsto_integral_abs_log_sum_exp_add_overlap_half_mul_sq_sub
    (e := fun s => b / 2 * s ^ 2) b hα (by fun_prop)
  refine ⟨Q, fun M hM h => ⟨hlim h M hM, fun ε hε => ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := moments_rademacherMeasure
  filter_upwards [eventually_sub_le_integral_perceptronFreeEnergy_half_mul_sq
    (μ := fun _ _ _ => rademacherMeasure) hb.le hP (fun _ _ _ => h1) (fun _ _ _ => le_rfl)
    (fun _ _ _ => h2) (fun _ _ _ => h3)
    (fun _ _ => ae_eq_one_or_eq_neg_one_rademacherMeasure.mono fun _ hy =>
      (abs_eq zero_le_one).2 hy) hα hM hε] with N hN
  linarith [sub_sq_div_le_of_tendsto_iSup_teacherParisiValue hb h hP (hQ h)]

end SpinGlasses
