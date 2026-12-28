/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.SmartPathDerivative
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaComparison
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProdFactorization
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# The second interpolation of the cavity in `M`

Talagrand, Section 5.3, (5.31)--(5.34) and Lemma 5.3.3, for a general field energy `V` and a set
`J` of removed constraints (the book's `J = {M, M - 1, M - 2}`). Each replica carries a state `x`
of the smart path and one more Gaussian coordinate `ξ̂_k` per constraint; the quenched randomness is
the disorder `ω` and one shared Gaussian `z_k` per constraint. With `θ_k = √q z_k + √(1 - q) ξ̂_k`
and the angle `s` (the book's `v = cos² s`), the field of a removed constraint `k ∈ J` is
`cos s · S_{k,t} + sin s · θ_k` (5.31) and the other fields are unchanged; the energy is the
smart-path energy of this field vector. The book's `ν_{t,v}` (5.33) is the replica average under
the product of the tilted laws: the ratio form (5.33) is the identity `integral_pi_tilted_eq_div`.

* `cavityFieldVec`, `cavityFieldEnergy`: the interpolated field vector and energy;
* `integral_pi_tilted_cavityFieldEnergy_zero`: (5.34), `ν_{t,1} = ν_t`, at fixed disorder;
* `abs_pairFieldEnergy_sub_le`: for the V-statistics energy `δ = 2 |c| |J| M D`, the book's
  `|−H| ≤ 3αD` twice.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace SpinGlasses

variable {N M : ℕ}

/-- **The interpolated field vector (5.31).** On the removed constraints `k ∈ J` the field is
`cos s · S_{k,t} + sin s · (√q z_k + √(1 - q) ξ̂_k)`; on the others it is `S_{k,t}`. -/
noncomputable def cavityFieldVec (J : Finset (Fin M)) (t q s : ℝ) (ω : SmartPathDisorder N M)
    (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) (k : Fin M) : ℝ :=
  if k ∈ J then Real.cos s * smartPathField t ω x.1 k +
    Real.sin s * (Real.sqrt q * z k + Real.sqrt (1 - q) * x.2 k)
  else smartPathField t ω x.1 k

/-- **The energy of the interpolating system (5.32).** The smart-path energy of the interpolated
field vector: `ε √(1 - t) y + V(S̃)`. -/
noncomputable def cavityFieldEnergy (V : (Fin M → ℝ) → ℝ) (J : Finset (Fin M)) (t q s : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) : ℝ :=
  ((x.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2 + V (cavityFieldVec J t q s ω z x)

/-- Unfolding of `cavityFieldVec`: the angle `s` rotates the fields on `J`, the fields off `J`
are the smart-path fields. -/
theorem cavityFieldVec_def (J : Finset (Fin M)) (t q s : ℝ) (ω : SmartPathDisorder N M)
    (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) (k : Fin M) :
    cavityFieldVec J t q s ω z x k = if k ∈ J then Real.cos s * smartPathField t ω x.1 k +
      Real.sin s * (Real.sqrt q * z k + Real.sqrt (1 - q) * x.2 k)
    else smartPathField t ω x.1 k := rfl

/-- Unfolding of `cavityFieldEnergy`. -/
theorem cavityFieldEnergy_def (V : (Fin M → ℝ) → ℝ) (J : Finset (Fin M)) (t q s : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldEnergy V J t q s ω z x =
      ((x.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2 + V (cavityFieldVec J t q s ω z x) := rfl

/-- The interpolated fields agree with the smart-path fields off the removed constraints. -/
theorem cavityFieldVec_of_notMem {J : Finset (Fin M)} {k : Fin M} (hk : k ∉ J) (t q s : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldVec J t q s ω z x k = smartPathField t ω x.1 k := by
  simp [cavityFieldVec_def, hk]

/-- At `s = 0` (the book's `v = 1`) the interpolated fields are the smart-path fields. -/
theorem cavityFieldVec_zero (J : Finset (Fin M)) (t q : ℝ) (ω : SmartPathDisorder N M)
    (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldVec J t q 0 ω z x = smartPathField t ω x.1 := by
  funext k
  rw [cavityFieldVec_def]
  split_ifs <;> simp

/-- At `s = 0` the energy of the interpolating system is the smart-path energy. -/
theorem cavityFieldEnergy_zero (V : (Fin M → ℝ) → ℝ) (J : Finset (Fin M)) (t q : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldEnergy V J t q 0 ω z x = smartPathFieldEnergy V t ω x.1 := by
  rw [cavityFieldEnergy_def, cavityFieldVec_zero, smartPathFieldEnergy_eq]

/-- The interpolated field vector is jointly measurable in the disorder `(ω, z)` and the state. -/
theorem measurable_cavityFieldVec (J : Finset (Fin M)) (t q s : ℝ) :
    Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (SmartPathState N M × (Fin M → ℝ)) => cavityFieldVec J t q s p.1.1 p.1.2 p.2 := by
  refine measurable_pi_iff.2 fun k => ?_
  have hS : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => smartPathField t p.1.1 p.2.1 k := by
    simp only [smartPathField_eq, smartPathFieldNoAux_eq]
    fun_prop
  have hz : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => p.1.2 k := by fun_prop
  have hξ : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => p.2.2 k := by fun_prop
  simp only [cavityFieldVec_def]
  split_ifs
  · exact (hS.const_mul _).add (((hz.const_mul _).add (hξ.const_mul _)).const_mul _)
  · exact hS

/-- The interpolated fields are measurable along measurable families of disorders and states
(proved coordinatewise: composing `measurable_cavityFieldVec` with a pairing times out). -/
theorem measurable_cavityFieldVec_comp {β : Type*} [MeasurableSpace β] (J : Finset (Fin M))
    (t q s : ℝ) {ω : β → SmartPathDisorder N M} {z : β → Fin M → ℝ}
    {x : β → SmartPathState N M × (Fin M → ℝ)} (hω : Measurable ω) (hz : Measurable z)
    (hx : Measurable x) : Measurable fun b => cavityFieldVec J t q s (ω b) (z b) (x b) := by
  refine measurable_pi_iff.2 fun k => ?_
  simp only [cavityFieldVec_def, smartPathField_eq, smartPathFieldNoAux_eq]
  split_ifs <;> fun_prop

/-- The energy of the interpolating system is jointly measurable in the disorder `(ω, z)` and
the state, for a measurable `V`. -/
theorem measurable_cavityFieldEnergy {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    (J : Finset (Fin M)) (t q s : ℝ) :
    Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (SmartPathState N M × (Fin M → ℝ)) => cavityFieldEnergy V J t q s p.1.1 p.1.2 p.2 := by
  simp only [cavityFieldEnergy_def]
  refine Measurable.add ?_ (hV.comp (measurable_cavityFieldVec J t q s))
  have hε : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => ((p.2.1.1.2 : ℤ) : ℝ) := by fun_prop
  exact (hε.mul_const _).mul ((measurable_snd.comp measurable_fst).comp measurable_fst)

/-- **(5.34) at fixed disorder.** At `s = 0` the new coordinates do not enter the energy, so a
function of the smart-path states has the same average as under the smart-path Gibbs law. -/
theorem integral_pi_tilted_cavityFieldEnergy_zero {R : Type*} [Fintype R]
    (V : (Fin M → ℝ) → ℝ) (J : Finset (Fin M)) (t q : ℝ) (ω : SmartPathDisorder N M)
    (z : Fin M → ℝ) (f : (R → SmartPathState N M) → ℝ) :
    ∫ σ : R → SmartPathState N M × (Fin M → ℝ), f (fun r => (σ r).1)
      ∂(Measure.pi fun _ : R => ((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted (cavityFieldEnergy V J t q 0 ω z)) =
      ∫ a, f a ∂(Measure.pi fun _ : R =>
        (smartPathBase N M).tilted (smartPathFieldEnergy V t ω)) := by
  have e : cavityFieldEnergy V J t q 0 ω z =
      fun p => smartPathFieldEnergy V t ω p.1 + (0 : (Fin M → ℝ) → ℝ) p.2 := by
    funext p
    rw [cavityFieldEnergy_zero]
    simp
  have h := integral_pi_tilted_prod_add_mul (μ := smartPathBase N M)
    (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1) (ι := R)
    (smartPathFieldEnergy V t ω) (0 : (Fin M → ℝ) → ℝ) f (fun _ => 1)
  rw [e]
  simpa using h

/-- **The V-statistics energy changes by at most `2 |c| |J| M D`** when the fields of the
constraints in `J` change: only the `≤ 2 |J| M` ordered pairs meeting `J` change, each by at most
`2D`. With `c = 1/N` and `|J| = 3` this is `6αD`, the book's `|−H| ≤ 3αD` for each of the two
energies in the proof of Lemma 5.3.3. -/
theorem abs_pairFieldEnergy_sub_le {c : ℝ} {u : ℝ → ℝ → ℝ} {D : ℝ} (hu : ∀ x y, |u x y| ≤ D)
    (J : Finset (Fin M)) {S S' : Fin M → ℝ} (h : ∀ k ∉ J, S k = S' k) :
    |pairFieldEnergy c u S - pairFieldEnergy c u S'| ≤ 2 * |c| * J.card * M * D := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  set ι : Fin M → ℝ := fun k => if k ∈ J then 1 else 0 with hι
  have hι0 (k : Fin M) : 0 ≤ ι k := by simp only [hι]; split_ifs <;> norm_num
  have hd (k₁ k₂ : Fin M) :
      |u (S k₁) (S k₂) - u (S' k₁) (S' k₂)| ≤ 2 * D * (ι k₁ + ι k₂) := by
    have h2 : |u (S k₁) (S k₂) - u (S' k₁) (S' k₂)| ≤ 2 * D :=
      (abs_sub _ _).trans (by linarith [hu (S k₁) (S k₂), hu (S' k₁) (S' k₂)])
    by_cases h₁ : k₁ ∈ J
    · refine h2.trans (le_mul_of_one_le_right (by positivity) ?_)
      simp only [hι, h₁, ite_true]
      linarith [hι0 k₂]
    by_cases h₂ : k₂ ∈ J
    · refine h2.trans (le_mul_of_one_le_right (by positivity) ?_)
      simp only [hι, h₂, ite_true]
      linarith [hι0 k₁]
    rw [h k₁ h₁, h k₂ h₂, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (add_nonneg (hι0 _) (hι0 _))
  have hsum : ∑ k : Fin M, ι k = J.card := by
    simp only [hι, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hbound : |∑ k₁, ∑ k₂ ∈ Finset.univ.erase k₁,
      (u (S k₁) (S k₂) - u (S' k₁) (S' k₂))| ≤ 4 * J.card * M * D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k₁ _ => (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k₁ _)
        fun _ _ _ => abs_nonneg _).trans (Finset.sum_le_sum fun k₂ _ => hd k₁ k₂))).trans_eq ?_
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
    ring
  rw [pairFieldEnergy_def, pairFieldEnergy_def, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [abs_mul, abs_div, abs_two]
  calc |c| / 2 * |∑ k₁, ∑ k₂ ∈ Finset.univ.erase k₁, (u (S k₁) (S k₂) - u (S' k₁) (S' k₂))|
      ≤ |c| / 2 * (4 * J.card * M * D) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring

end SpinGlasses
