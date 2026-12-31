/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.CharacterEnergy
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.DiagonalVariance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.CharacterOverlaps
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.TiltedChainResponse
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainHessian
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Interpolation between spin glasses with different variances of the couplings

Two spin glasses on the same configurations, with independent centred Gaussian couplings, are
compared along the segment between the variances of their couplings. The derivative of the free
energy is a linear function of overlaps. If a hierarchy of small Gaussian fields is added to the
system, then these overlaps satisfy a matrix inequality on average over the levels of the
hierarchy. The number of levels is finite, and the fields change the free energy only a little.

The configurations are the elements of any group with a left-invariant probability measure, and the
interactions are characters with the values `±1`.

## Main results

* `ProbabilityTheory.exists_overlap_interpolation`

## References

* [E. Marinari, J.-C. Mourrat, G. Parisi, arXiv:2612.39737], Sections 3 and 4. There the
  hierarchy has a continuum of levels and the interactions are the edges of a graph.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {𝒢 : Type*} [Group 𝒢] [MeasurableSpace 𝒢] {ρ : Measure 𝒢} [IsProbabilityMeasure ρ]

variable {J κ : Type*} [Fintype J] [Fintype κ] {χ : J → 𝒢 →* ℤˣ} {s : κ → 𝒢 →* ℤˣ}

/-- The mean log-partition function of independent Gaussian couplings with the variances `w j`. -/
local notation "𝐅[" w "]" => ∫ z, Real.log (∫ σ, Real.exp (characterEnergy χ σ fun j =>
  Real.sqrt (w j) * z j) ∂ρ) ∂Measure.pi fun _ : J => gaussianReal 0 1

omit [IsProbabilityMeasure ρ] in
/-- Coordinates with variance `0` do not contribute. -/
private theorem integral_log_sumElim_zero (hχ : ∀ j, Measurable fun σ => ((χ j σ : ℤ) : ℝ))
    [SFinite ρ] (w : J → ℝ) :
    ∫ z, Real.log (∫ σ, Real.exp (characterEnergy (Sum.elim χ s) σ
      fun a => √(Sum.elim w (fun _ => 0) a) * z a) ∂ρ)
        ∂(Measure.pi fun _ : J ⊕ κ => gaussianReal 0 1) = 𝐅[w] := by
  have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : J ⊕ κ => gaussianReal 0 1)
    Function.Embedding.inl
  have hm : Measurable fun z : J → ℝ => Real.log (∫ σ, Real.exp (characterEnergy χ σ fun j =>
      √(w j) * z j) ∂ρ) := by
    have h : StronglyMeasurable (Function.uncurry fun (z : J → ℝ) σ => Real.exp (characterEnergy χ σ
        fun j => √(w j) * z j)) := by
      simp only [Function.uncurry_def, characterEnergy_apply]
      exact (Finset.measurable_fun_sum _ fun a _ =>
        ((hχ a).comp measurable_snd).mul (by fun_prop)).exp.stronglyMeasurable
    exact h.integral_prod_right.measurable.log
  rw [← hmp.map_eq, integral_map hmp.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp [characterEnergy_apply]

/-- **A change of the first step** of a recursion: it changes only the function `U 0`. -/
private theorem exists_recursion_change_first_step {I : Type*} [Fintype I] {n : ℕ} (hn : 0 < n)
    {U : ℕ → (I → ℝ) → ℝ} {ζ : ℕ → ℝ} {c : I → ℝ}
    (hU : ∀ (i : Fin n) x, U i x = logMeanExp (fun z : EuclideanSpace ℝ I =>
      U (i + 1) (x + diagonalScaling c z)) (stdGaussian (EuclideanSpace ℝ I)) (ζ i)) (c₀ : I → ℝ) :
    ∃ V : ℕ → (I → ℝ) → ℝ, V 1 = U 1 ∧ V n = U n ∧ ∀ (i : Fin n) x,
      V i x = logMeanExp (fun z : EuclideanSpace ℝ I =>
        V (i + 1) (x + diagonalScaling (if i.val = 0 then c₀ else c) z))
          (stdGaussian (EuclideanSpace ℝ I)) (ζ i) := by
  refine ⟨fun j => if j = 0 then fun x => logMeanExp (fun z : EuclideanSpace ℝ I =>
    U 1 (x + diagonalScaling c₀ z)) (stdGaussian (EuclideanSpace ℝ I)) (ζ 0) else U j, by simp,
    by simp [hn.ne'], fun i x => ?_⟩
  by_cases hi : i.val = 0
  · simp [hi]
  · simp only [hi, ite_false, Nat.succ_ne_zero]
    exact hU i x

/-- The cost of fields of the variance `b ^ 2` for the characters `s k` at each of the levels. -/
private theorem integral_recursion_sumElim_sub_mem_Icc
    (hχ : ∀ j, Measurable fun σ => ((χ j σ : ℤ) : ℝ))
    (hs : ∀ k, Measurable fun σ => ((s k σ : ℤ) : ℝ)) {n : ℕ} (hn : 0 < n) {b : ℝ}
    {U : ℕ → (J ⊕ κ → ℝ) → ℝ} {ζ : ℕ → ℝ} (hζ : ∀ i < n, ζ i ∈ Set.Icc 0 1)
    (hUn : ∀ x, U n x = Real.log (∫ σ, Real.exp (characterEnergy (Sum.elim χ s) σ x) ∂ρ))
    (hU : ∀ (i : Fin n) x, U i x = logMeanExp (fun z : EuclideanSpace ℝ (J ⊕ κ) =>
      U (i + 1) (x + diagonalScaling (Sum.elim (fun _ => 0) fun _ => b) z))
        (stdGaussian (EuclideanSpace ℝ (J ⊕ κ))) (ζ i)) {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    ∫ z, U 1 (fun a => √(Sum.elim w (fun _ => b ^ 2) a) * z a)
      ∂(Measure.pi fun _ : J ⊕ κ => gaussianReal 0 1) - 𝐅[w] ∈
        Set.Icc 0 (n * (Fintype.card κ * b ^ 2 / 2)) := by
  have h := integral_recursion_sub_mem_Icc (Sum.rec hχ hs) hUn hU hζ hn
    (w := Sum.elim w fun _ => 0) (Sum.rec hw fun _ => le_rfl)
  rw [integral_log_sumElim_zero hχ] at h
  have e1 (a : J ⊕ κ) : Sum.elim w (fun _ => 0) a + Sum.elim (fun _ => 0) (fun _ => b) a ^ 2 =
      Sum.elim w (fun _ => b ^ 2) a := by
    rcases a with a | a <;> simp
  have e2 : ∑ a : J ⊕ κ, Sum.elim (fun _ => 0) (fun _ => b) a ^ 2 = Fintype.card κ * b ^ 2 := by
    simp [Fintype.sum_sum_type]
  simpa only [e1, e2] using h

/-- **Interpolation between two families of variances, with overlaps at many levels.** Let the
energy be `∑ j, χ j σ * x j` for characters `χ j` with the values `±1`, with independent centred
Gaussian coefficients. Let `F w` be the mean of the logarithm of the partition function for the
variances `w j`, and let `s k`, for `k` in `κ`, be a second finite family of characters. For
`n = K * q` levels and every `b > 0` there are functionals `P i`, one for each level, with these
properties.

* `P i 1 = 1`, and `P i f` lies in `[0, 1]` if `|f| ≤ 1`.
* `F w₁ - F w₀` is half the sum over `j` of `w₁ j - w₀ j` times `1` minus the mean over the levels
  of `P i (χ j)`, up to an error of at most `n |κ| b² / 2`.
* The matrices `P i (s k * s l) - P i (s k) * P i (s l)` are positive semidefinite, and their sum
  over the levels is at most `5 K² / b² + S`, where `S` is positive semidefinite with diagonal
  entries of at most `13 q + 10 K²`.
* `P i (f ∘ g) = P i f` for every symmetry `g` of the system that permutes the two families of
  characters and preserves the variances.

The number `P i f` is the mean of `f σ * f τ` for two replicas `σ` and `τ` whose paths separate at
the level `i`, in the system with an additional hierarchy of small Gaussian fields for the
characters `s k`. The reference measure `ρ` is any left-invariant probability measure on a group. -/
theorem exists_overlap_interpolation (hχ : ∀ j, Measurable fun σ => ((χ j σ : ℤ) : ℝ))
    (hs : ∀ k, Measurable fun σ => ((s k σ : ℤ) : ℝ)) [MeasurableMul 𝒢] [ρ.IsMulLeftInvariant]
    [DecidableEq κ] {n K q : ℕ} (hn : n = K * q) (hq : 0 < q) (hK : 0 < K) {b : ℝ} (hb : 0 < b)
    {w₀ w₁ : J → ℝ} (h₀ : ∀ j, 0 ≤ w₀ j) (h₁ : ∀ j, 0 ≤ w₁ j) :
    ∃ P : Fin n → (𝒢 → ℝ) → ℝ,
      (∀ i, P i (fun _ => 1) = 1) ∧ (∀ i f, Measurable f → (∀ σ, |f σ| ≤ 1) → P i f ∈ Set.Icc 0 1) ∧
      |𝐅[w₁] - 𝐅[w₀] - 2⁻¹ * ∑ j, (w₁ j - w₀ j) *
        (1 - (n : ℝ)⁻¹ * ∑ i, P i fun σ => ((χ j σ : ℤ) : ℝ))| ≤
          n * (Fintype.card κ * b ^ 2 / 2) ∧
      (∀ i, (Matrix.of fun k l => P i (fun σ => ((s k σ : ℤ) : ℝ) * ((s l σ : ℤ) : ℝ)) -
        P i (fun σ => ((s k σ : ℤ) : ℝ)) * P i (fun σ => ((s l σ : ℤ) : ℝ))).PosSemidef) ∧
      (∃ S : Matrix κ κ ℝ, S.PosSemidef ∧ (∀ k, S k k ≤ 13 * q + 10 * K ^ 2) ∧
        ((5 * K ^ 2 * (b ^ 2)⁻¹) • (1 : Matrix κ κ ℝ) + S - ∑ i, Matrix.of fun k l =>
          P i (fun σ => ((s k σ : ℤ) : ℝ) * ((s l σ : ℤ) : ℝ)) -
            P i (fun σ => ((s k σ : ℤ) : ℝ)) * P i (fun σ => ((s l σ : ℤ) : ℝ))).PosSemidef) ∧
      ∀ {g : 𝒢 → 𝒢} (_ : MeasurePreserving g ρ ρ) (_ : MeasurableEmbedding g) {πJ : Equiv.Perm J}
        {πκ : Equiv.Perm κ} (_ : ∀ j σ, χ (πJ j) σ = χ j (g σ)) (_ : ∀ k σ, s (πκ k) σ = s k (g σ))
        (_ : ∀ j, w₀ (πJ j) = w₀ j) (_ : ∀ j, w₁ (πJ j) = w₁ j) (i : Fin n) (f : 𝒢 → ℝ),
        P i (fun σ => f (g σ)) = P i f := by
  classical
  have hn0 : 0 < n := hn ▸ Nat.mul_pos hK hq
  have hψ : ∀ a, Measurable fun σ => ((Sum.elim χ s a σ : ℤ) : ℝ) := Sum.rec hχ hs
  set c : J ⊕ κ → ℝ := Sum.elim (fun _ => 0) fun _ => b with hc
  set ζ : ℕ → ℝ := fun j => j / n
  obtain ⟨U, hUn, hU⟩ := exists_logMeanExp_recursion (fun _ : Fin n => diagonalScaling c)
    (fun _ => stdGaussian (EuclideanSpace ℝ (J ⊕ κ))) ζ
    fun x => Real.log (∫ σ, Real.exp (characterEnergy (Sum.elim χ s) σ x) ∂ρ)
  obtain ⟨D₂, K', hU1⟩ := exists_hasLipschitzHessian_of_recursion (j := 1)
    (A := fun _ z => diagonalScaling c z) (fun _ => (diagonalScaling c).continuous.measurable)
    (fun _ => integrable_exp_mul_norm_clm_stdGaussian (diagonalScaling c)) hU
    (D := Fintype.card (J ⊕ κ))
    (by rw [hUn]; exact exists_hasLipschitzHessian_log_integral_exp_characterEnergy hψ) hn0
  have hcost {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) := integral_recursion_sumElim_sub_mem_Icc hχ hs hn0
    (fun i hi => ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hi.le) (by positivity)⟩)
    (fun x => congrFun hUn x) hU hw
  obtain ⟨t, ht, hpath⟩ := hU1.exists_integral_sqrt_mul_sub_eq
    (w₀ := Sum.elim w₀ fun _ => b ^ 2) (w₁ := Sum.elim w₁ fun _ => b ^ 2)
    (Sum.rec h₀ fun _ => sq_nonneg b) (Sum.rec h₁ fun _ => sq_nonneg b)
  set c₀ : J ⊕ κ → ℝ := fun a => √(Sum.elim w₀ (fun _ => b ^ 2) a +
    t * (Sum.elim w₁ (fun _ => b ^ 2) a - Sum.elim w₀ (fun _ => b ^ 2) a)) with hc₀
  obtain ⟨V, hV1, hVn', hV⟩ := exists_recursion_change_first_step hn0 hU c₀
  have hVn (x) : V n x = Real.log (∫ σ, Real.exp (characterEnergy (Sum.elim χ s) σ x) ∂ρ) := by
    rw [hVn', hUn]
  have hresp (j : J) := integral_fderiv_fderiv_characterEnergy_eq hψ hV hVn hn0
    (fun _ _ => rfl) (Sum.inl j)
  simp only [hV1, ite_true, Sum.elim_inl] at hresp
  refine ⟨fun i => levelOverlap (fun i : Fin n => diagonalScaling (if i.val = 0 then c₀ else c))
    (fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (J ⊕ κ))) ζ V ρ
      (fun σ x => characterEnergy (Sum.elim χ s) σ x) (i + 1),
    fun i => levelOverlap_characterEnergy_one hψ hV hVn i.isLt,
    fun i f hf hf1 => levelOverlap_characterEnergy_mem_Icc hψ hV hVn hf hf1 i.isLt, ?_,
    fun i => posSemidef_levelOverlap_characterEnergy hψ hV hVn hs
      (fun k σ => (abs_unit_intCast _).le) i.isLt,
    exists_posSemidef_sum_levelOverlap_le hψ hV hVn Sum.inr_injective hn hq hK
      (fun _ _ => rfl) hb.ne' fun i k => ?_, fun {g} hg hgi πJ πκ hπJ hπκ hw₀ hw₁ i f => ?_⟩
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_self, zero_mul,
      Finset.sum_const_zero, add_zero] at hpath
    simp only [← hresp]
    obtain ⟨h2, h3⟩ := hcost h₀
    obtain ⟨h4, h5⟩ := hcost h₁
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · by_cases hi : i.val = 0 <;> simp [hi, hc, hc₀, hb.le]
  · refine levelOverlap_characterEnergy_comp hV hVn hg hgi (π := Equiv.sumCongr πJ πκ)
      (Sum.rec hπJ hπκ) (fun i a => ?_) i.isLt f
    by_cases hi : i.val = 0 <;> rcases a with a | a <;> simp [hi, hc, hc₀, hw₀, hw₁]

end ProbabilityTheory
