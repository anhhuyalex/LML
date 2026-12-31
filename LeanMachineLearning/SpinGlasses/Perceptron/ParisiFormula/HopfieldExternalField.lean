/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import Mathlib.Analysis.InnerProductSpace.PiL2
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
import LeanMachineLearning.ForMathlib.Topology.Order.TendstoAtTopOfRatio
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldBoundedPatternLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldRetainedFields
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldRetainedLowerBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticTruncation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.BoundedMoments
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The Hopfield model with bounded entries as a model with random external fields

This file combines `HopfieldRetainedLowerBound.lean` and `HopfieldRetainedFields.lean`. The mean
free energy per spin of the Hopfield model with independent bounded entries is, up to `ε`, the
largest mean free energy per spin of finitely many simpler models. In these models all patterns are
Gaussian, and the spins are in a random external field with independent values at the sites. The
field is a linear combination of a bounded number of patterns of the Hopfield model. So the limit of
the free energy follows from the limits of the models with Gaussian patterns in a random external
field.

## Main results

* `SpinGlasses.integral_external_field_sub_le`: every external field gives a lower bound for the
  model with retained patterns.
* `SpinGlasses.exists_eventually_external_field_bounds`: the two bounds for the Hopfield model.

## References

* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306, Theorem 1.4: the case of random signs. No source was found for
  other laws of the entries.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

open scoped IsingPerturbation

variable {b α : ℝ} {M : ℕ → ℕ} {ι : Type*} [Fintype ι]

/-- More retained patterns increase the mean free energy: the patterns of a set `S` give at most the
mean free energy for all patterns `x (e c)`, if `S` is in the range of the embedding `e`. -/
private theorem integral_retained_le_of_subset (hb : 0 ≤ b) {N m : ℕ} (hN : N ≠ 0)
    {ρ : Fin m → Fin N → Measure ℝ} [∀ a i, IsProbabilityMeasure (ρ a i)]
    (h2 : ∀ a i, MemLp (fun t : ℝ => t) 2 (ρ a i)) (e : ι ↪ Fin m) {S : Finset (Fin m)}
    (hS : S ⊆ Finset.univ.map e) :
    ∫ x : Fin m → Fin N → ℝ, (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ a ∈ S, b / 2 * patternField[N, σ, x a] ^ 2 +
          ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N]
        ∂(Measure.pi fun a => Measure.pi (ρ a)) ≤
      ∫ x : ι → Fin N → ℝ, (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ a, b / 2 * patternField[N, σ, x a] ^ 2 +
          ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N]
        ∂(Measure.pi fun a => Measure.pi (ρ (e a))) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.2 N.cast_nonneg
  have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun a => Measure.pi (ρ a)) e
  have hi := (integrable_integral_log_sum_exp_add_sum_sq (b := b) (m := m) hN
    (ρ := fun a => ρ (e a)) fun a i => h2 (e a) i).const_mul (N : ℝ)⁻¹
  rw [← hmp.map_eq, integral_map hmp.aemeasurable (hmp.map_eq.symm ▸ hi.aestronglyMeasurable)]
  refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg hN0 (integral_nonneg fun g =>
    Real.log_nonneg (Finset.one_le_inv_mul_sum_exp (by positivity) (by simp) fun σ _ =>
      by positivity))) (hmp.integrable_comp_of_integrable hi) (.of_forall fun x => ?_)
  have h := integral_log_sum_exp_le_add_of_injective (k := 0) (ν := patternLaw[m, N])
    (E := fun g (σ : Fin N → ℤˣ) => -Real.log (2 ^ N) +
      (∑ a ∈ S, b / 2 * patternField[N, σ, x a] ^ 2 + ∑ a, b / 2 * patternField[N, σ, g a] ^ 2))
    (H := fun g (σ : Fin N → ℤˣ) => -Real.log (2 ^ N) +
      (∑ a, b / 2 * patternField[N, σ, x (e a)] ^ 2 + ∑ a, b / 2 * patternField[N, σ, g a] ^ 2))
    (integrable_energy_add_sum_sq hN _) (integrable_energy_add_sum_sq hN _)
    Function.injective_id fun g σ => by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hS fun a _ _ =>
        (by positivity : 0 ≤ b / 2 * patternField[N, σ, x a] ^ 2)
      rw [Finset.sum_map] at h1
      rw [id_eq]
      linarith
  beta_reduce at h
  simp only [← log_inv_two_pow_mul_sum_exp, add_zero] at h
  exact mul_le_mul_of_nonneg_left h hN0

/-- The mean free energy with the retained patterns in the range of an embedding `e` is the one with
the patterns `x (e c)`. -/
private theorem integral_retained_map_eq {N m : ℕ} (hN : N ≠ 0)
    {ρ : Fin m → Fin N → Measure ℝ} [∀ a i, IsProbabilityMeasure (ρ a i)]
    (h2 : ∀ a i, MemLp (fun t : ℝ => t) 2 (ρ a i)) (e : ι ↪ Fin m) :
    ∫ x : Fin m → Fin N → ℝ, (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ a ∈ Finset.univ.map e, b / 2 * patternField[N, σ, x a] ^ 2 +
          ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N]
        ∂(Measure.pi fun a => Measure.pi (ρ a)) =
      ∫ x : ι → Fin N → ℝ, (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ a, b / 2 * patternField[N, σ, x a] ^ 2 +
          ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N]
        ∂(Measure.pi fun a => Measure.pi (ρ (e a))) := by
  have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun a => Measure.pi (ρ a)) e
  have hi := (integrable_integral_log_sum_exp_add_sum_sq (b := b) (m := m) hN
    (ρ := fun a => ρ (e a)) fun a i => h2 (e a) i).const_mul (N : ℝ)⁻¹
  rw [← hmp.map_eq, integral_map hmp.aemeasurable (hmp.map_eq.symm ▸ hi.aestronglyMeasurable)]
  simp only [Finset.sum_map]

/-- For every vector `y`, the mean free energy per spin with the random external field
`b ∑ a, y a x a`, minus `b |y|² / 2`, is at most the one with the retained patterns `x a`. -/
theorem integral_external_field_sub_le (hb : 0 ≤ b) {N m : ℕ} (hN : N ≠ 0)
    {ρ : ι → Fin N → Measure ℝ} [∀ a i, IsProbabilityMeasure (ρ a i)]
    (h2 : ∀ a i, MemLp (fun t : ℝ => t) 2 (ρ a i)) (y : ι → ℝ) :
    ∫ x : ι → Fin N → ℝ, (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ i, b * (∑ a, y a * x a i) * ((σ i : ℤ) : ℝ) +
          ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N]
        ∂(Measure.pi fun a => Measure.pi (ρ a)) - b / 2 * ∑ a, y a ^ 2 ≤
      ∫ x : ι → Fin N → ℝ, (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ a, b / 2 * patternField[N, σ, x a] ^ 2 +
          ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[m, N]
        ∂(Measure.pi fun a => Measure.pi (ρ a)) := by
  have hX := (memLp_integral_log_sum_exp_field (b := b) (m := m) hN h2 fun a => b * y a
    ).integrable one_le_two |>.const_mul (N : ℝ)⁻¹
  have hfield (x : ι → Fin N → ℝ) (i : Fin N) :
      ∑ a, b * y a * x a i = b * ∑ a, y a * x a i := by
    simp only [Finset.mul_sum, mul_assoc]
  simp only [hfield] at hX
  have h3 := integral_mono (hX.sub (integrable_const (b / 2 * ∑ a, y a ^ 2)))
    ((integrable_integral_log_sum_exp_add_sum_sq (b := b) (m := m) hN h2).const_mul (N : ℝ)⁻¹)
    fun x => integral_log_sum_exp_field_sub_le hb hN x y
  simp only [Pi.sub_apply] at h3
  rwa [integral_sub hX (integrable_const _), integral_const, probReal_univ, one_smul] at h3

/-- **The Hopfield model with bounded entries is given by random external fields.** Let `b ≥ 0` and
`M N / N → α > 0`, and let the entries of the patterns `x a` be independent with mean `0`,
variance `1` and values in `[-R, R]`. For every `ε > 0` there are a number `k` and a finite set `T`
of vectors in `ℝ^k` such that the following holds for all large `N`. Let `V e y` be the mean free
energy per spin of the model with `M N` Gaussian patterns in the random external field
`b ∑ c, y c x (e c)`, minus `b |y|² / 2`, for `k` different patterns `x (e c)`. Then `V e y` is at
most the mean free energy per spin of the Hopfield model plus `ε`, for all `e` and all `y ∈ ℝ^k`.
For one `e` and one `y ∈ T` it is at least the mean free energy per spin minus `ε`. -/
theorem exists_eventually_external_field_bounds (hb : 0 ≤ b)
    {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)]
    {R : ℝ} (hR : ∀ N a i, ∀ᵐ y ∂μ N a i, |y| ≤ R) (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0)
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (T : Finset (EuclideanSpace ℝ (Fin k))), ∀ᶠ N : ℕ in atTop,
      (∀ (e : Fin k ↪ Fin (M N)) (y : EuclideanSpace ℝ (Fin k)),
        ∫ x : Fin k → Fin N → ℝ, (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ *
          ∑ σ : Fin N → ℤˣ, Real.exp (∑ i, b * (∑ a, y a * x a i) * ((σ i : ℤ) : ℝ) +
            ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[M N, N]
          ∂(Measure.pi fun a => Measure.pi (μ N (e a))) - b / 2 * ∑ a, y a ^ 2 ≤
        (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
          ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a)) + ε) ∧
      ∃ e : Fin k ↪ Fin (M N), ∃ y ∈ T,
        (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
          ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a)) ≤
        ∫ x : Fin k → Fin N → ℝ, (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ *
          ∑ σ : Fin N → ℤˣ, Real.exp (∑ i, b * (∑ a, y a * x a i) * ((σ i : ℤ) : ℝ) +
            ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[M N, N]
          ∂(Measure.pi fun a => Measure.pi (μ N (e a))) - b / 2 * ∑ a, y a ^ 2 + ε := by
  have h2' (N a : ℕ) (i : Fin N) : MemLp (fun t : ℝ => t) 2 (μ N a i) :=
    .of_bound (by fun_prop) R (hR N a i)
  have hm (N a : ℕ) (i : Fin N) := integrable_and_integral_norm_pow_le_of_ae_norm_le
    (f := fun y : ℝ => y) (ν := μ N a i) (by fun_prop) (hR N a i) 3
  simp only [Real.norm_eq_abs] at hm
  obtain ⟨k, hk⟩ := exists_eventually_integral_perceptronFreeEnergy_half_mul_sq_le_of_retained hb
    hα hM R (half_pos hε)
  obtain ⟨T, hT, hf⟩ :=
    exists_finset_eventually_abs_integral_integral_log_sum_exp_sq_sub_sup'_field_le
      (ι := Fin k) (R := R) hb hα hM (half_pos hε)
  refine ⟨k, T, ?_⟩
  filter_upwards [hk, hf, eventually_forall_integral_integral_log_sum_exp_retained_le hb
    (hm · · · |>.1) (hm · · · |>.2) h1 h2 hα hM k hε, eventually_ne_atTop 0,
    (Filter.Tendsto.atTop_of_tendsto_natCast_div tendsto_id hα hM).eventually_ge_atTop k]
    with N hu hfN hl hN0 hkM
  refine ⟨fun e y => ?_, ?_⟩
  · have h := hl (Finset.univ.map e) (by simp)
    rw [integral_retained_map_eq hN0 (ρ := fun a i => μ N a i) (fun a i => h2' N a i) e] at h
    exact (integral_external_field_sub_le hb hN0 (fun a i => h2' N (e a) i) y).trans h
  · have : Nonempty (Fin k ↪ Fin (M N)) := ⟨Fin.castLEEmb hkM⟩
    set V : (Fin k ↪ Fin (M N)) → EuclideanSpace ℝ (Fin k) → ℝ := fun e y =>
      ∫ x : Fin k → Fin N → ℝ, (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ *
          ∑ σ : Fin N → ℤˣ, Real.exp (∑ i, b * (∑ a, y a * x a i) * ((σ i : ℤ) : ℝ) +
            ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[M N, N]
          ∂(Measure.pi fun a => Measure.pi (μ N (e a))) - b / 2 * ∑ a, y a ^ 2
    obtain ⟨⟨e, y⟩, hy, hmax⟩ := Finset.exists_max_image (Finset.univ ×ˢ T) (fun p => V p.1 p.2)
      (Finset.univ_nonempty.product hT)
    refine ⟨e, y, (Finset.mem_product.1 hy).2, ?_⟩
    refine (hu (fun a i => μ N a i) (fun a i => h1 N a i) (fun a i => h2 N a i)
      (fun a i => hR N a i) (V e y + ε / 2) fun S hS => ?_).trans_eq
        ((add_assoc _ _ _).trans (congrArg (V e y + ·) (add_halves ε)))
    obtain ⟨S', hSS, -, hS'⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hS
      (by simpa using hkM)
    let e' : Fin k ↪ Fin (M N) := (S'.equivFinOfCardEq hS').symm.toEmbedding.trans (.subtype _)
    have hSe : S ⊆ Finset.univ.map e' := fun a ha => Finset.mem_map.2
      ⟨S'.equivFinOfCardEq hS' ⟨a, hSS ha⟩, Finset.mem_univ _, by simp [e']⟩
    refine (integral_retained_le_of_subset hb hN0 (ρ := fun a i => μ N a i)
      (fun a i => h2' N a i) e' hSe).trans ?_
    have h4 := (abs_le.1 (hfN (fun a => μ N (e' a)) fun a i => hR N (e' a) i)).2
    have h5 : T.sup' hT (V e') ≤ V e y := Finset.sup'_le _ _ fun z hz =>
      hmax (e', z) (Finset.mem_product.2 ⟨Finset.mem_univ _, hz⟩)
    linarith

end SpinGlasses
