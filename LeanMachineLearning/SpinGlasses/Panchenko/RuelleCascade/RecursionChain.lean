/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionTiltedMean
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.PrefixSecondMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiSnoc
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionFirstVariation
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# The Markov chain of the Parisi recursion, driven by independent labels

After a change of density by `exp (f (field))`, the marks on a path of a Ruelle cascade form a
Markov chain: the step at the level `p` is Gaussian, tilted by the function at the next level of the
Parisi recursion of `f`. The chain is written here as a function of independent labels
`t 0, t 1, …`. Its means and conditional means given the first `p` labels are the means
`parisiRecursionMean` of the recursion. So the second moment of a conditional mean, which describes
two replicas whose paths separate at the level `p`, is a quantity of the recursion.

## Main results

* `SpinGlasses.withDensity_ofReal_exp_div_rpow_eq_tilted`: the density of one step is a tilt.
* `SpinGlasses.integral_comp_chain_eq_parisiRecursionMean`: the law of the chain at a level.
* `SpinGlasses.prefixCondMean_comp_chain_eq_parisiRecursionMean`: the conditional means.
* `SpinGlasses.prefixSecondMoment_comp_chain_eq_parisiRecursionMean`: their second moments.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal

namespace SpinGlasses

/-- **The density of a step of the recursion is a tilt.** If `u = ζ⁻¹ log ∫ exp (ζ V)`, then the
density `(exp V / exp u) ^ ζ` is the one of the measure tilted by `ζ V`. -/
theorem withDensity_ofReal_exp_div_rpow_eq_tilted {T : Type*} [MeasurableSpace T] {γ : Measure T}
    [NeZero γ] {ζ u : ℝ} (hζ : 0 < ζ) {V : T → ℝ}
    (hV : Integrable (fun y => Real.exp (ζ * V y)) γ) (hu : u = logMeanExp V γ ζ) :
    γ.withDensity (fun y => (ENNReal.ofReal (Real.exp (V y)) /
      ENNReal.ofReal (Real.exp u)) ^ ζ) = γ.tilted fun y => ζ * V y := by
  have hp := integral_exp_pos hV
  have e : Real.exp (ζ * u) = ∫ y, Real.exp (ζ * V y) ∂γ := by
    rw [hu, logMeanExp_of_ne_zero hζ.ne', mul_inv_cancel_left₀ hζ.ne', Real.exp_log hp]
  refine congrArg _ (funext fun y => ?_)
  have hy : (Real.exp (V y) / Real.exp u) ^ ζ =
      Real.exp (ζ * V y) / ∫ y, Real.exp (ζ * V y) ∂γ := by
    rw [← e, ← Real.exp_sub, ← Real.exp_sub, ← Real.exp_mul]
    exact congrArg _ (by ring)
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (by positivity), hy]

section Chain

variable {r : ℕ} {ζ δ : ℕ → ℝ} {f : ℝ → ℝ} {L : ℝ≥0} {T : Type*} [MeasurableSpace T]
  {τ : Measure T} [IsProbabilityMeasure τ] {F' : (p : ℕ) → (Fin p → ℝ) → T → ℝ}
  {Θ : (p : ℕ) → (Fin p → T) → Fin p → ℝ}

/-- The function at level `p` of the recursion. -/
local notation "U(" p ")" => parisiRecursion f (r - p) (fun q => ζ (p + q)) fun q => δ (p + q)

/-- The chain at level `p`. -/
local notation "Z(" x ", " p ")" => fun θ => x + ∑ i : Fin p, δ i * Θ p θ i

/-- **The law of the chain at a level.** The mean of a function `B` of the chain at the level `p` is
the mean `parisiRecursionMean` of the recursion up to this level. -/
theorem integral_comp_chain_eq_parisiRecursionMean (hf : LipschitzWith L f)
    (hF' : ∀ p, Measurable (uncurry (F' p))) (hΘ : ∀ p, Measurable (Θ p))
    (hs : ∀ p θ t, Θ (p + 1) (Fin.snoc θ t) = Fin.snoc (Θ p θ) (F' p (Θ p θ) t)) (x : ℝ)
    (hτ : ∀ p < r, ∀ θ : Fin p → ℝ, τ.map (F' p θ) = (gaussianReal 0 1).tilted fun y =>
      ζ p * U(p + 1) (x + ∑ i : Fin p, δ i * θ i + δ p * y)) :
    ∀ p ≤ r, ∀ {B : ℝ → ℝ}, Measurable B → ∀ {C : ℝ}, (∀ y, |B y| ≤ C) →
      ∫ θ, B (Z(x, p) θ) ∂(Measure.pi fun _ : Fin p => τ) =
        parisiRecursionMean U(p) B p ζ δ x := by
  intro p
  induction p with
  | zero => intro _ B _ C _; simp [parisiRecursionMean_zero]
  | succ p ih =>
    intro hp B hB C hC
    have hstep (θ : Fin p → T) : ∫ t, B (Z(x, p + 1) (Fin.snoc θ t)) ∂τ =
        parisiRecursionMean U(p + 1) B 1 (fun q => ζ (p + q)) (fun q => δ (p + q))
          (Z(x, p) θ) := by
      have hm : Measurable (F' p (Θ p θ)) := (hF' p).comp measurable_prodMk_left
      rw [parisiRecursionMean_succ]
      simp only [parisiRecursionMean_zero, parisiRecursion_zero, add_zero]
      rw [← hτ p hp (Θ p θ), integral_map hm.aemeasurable
        (Measurable.aestronglyMeasurable (by fun_prop))]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [hs, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
        Fin.val_last, add_assoc]
    have hZ : Measurable fun q : T × (Fin p → T) =>
        B (Z(x, p + 1) (Fin.snoc (α := fun _ => T) q.2 q.1)) := by
      have h1 : Measurable fun q : T × (Fin p → T) =>
          (Fin.snoc (α := fun _ => T) q.2 q.1 : Fin (p + 1) → T) :=
        (measurable_fin_snoc_pair (α := fun _ => T)).comp (measurable_snd.prodMk measurable_fst)
      have h2 := (hΘ (p + 1)).comp h1
      have h3 (i : Fin (p + 1)) := (measurable_pi_apply i).comp h2
      exact hB.comp (measurable_const.add (Finset.measurable_fun_sum _ fun i _ =>
        (h3 i).const_mul _))
    rw [integral_pi_snoc τ (fun θ => B (Z(x, p + 1) θ)), integral_prod_symm _
      (.of_bound hZ.aestronglyMeasurable C (ae_of_all _ fun q => hC _))]
    simp only [hstep]
    rw [parisiRecursionMean_level_succ f B hp ζ δ]
    exact ih (by omega) (measurable_parisiRecursionMean
      (lipschitzWith_parisiRecursion hf _ _ _).continuous.measurable hB _ _ _)
      (fun y => abs_parisiRecursionMean_le _ hC _ _ _ _)

/-- **The conditional means of the chain.** The mean of `A` at the end of the chain, given the first
`p` labels, is the mean of the recursion over the last `r - p` levels, started at the chain. -/
theorem prefixCondMean_comp_chain_eq_parisiRecursionMean
    (hF' : ∀ p, Measurable (uncurry (F' p))) (hΘ : ∀ p, Measurable (Θ p))
    (hs : ∀ p θ t, Θ (p + 1) (Fin.snoc θ t) = Fin.snoc (Θ p θ) (F' p (Θ p θ) t)) (x : ℝ)
    (hf : LipschitzWith L f)
    (hτ : ∀ p < r, ∀ θ : Fin p → ℝ, τ.map (F' p θ) = (gaussianReal 0 1).tilted fun y =>
      ζ p * U(p + 1) (x + ∑ i : Fin p, δ i * θ i + δ p * y))
    {A : ℝ → ℝ} (hA : Measurable A) {C : ℝ} (hC : ∀ y, |A y| ≤ C) (n : ℕ) :
    ∀ p : ℕ, ∀ hp : p + n = r, ∀ θ : Fin p → T,
      prefixCondMean τ r (fun θ => A (Z(x, r) θ)) ⟨p, by omega⟩ θ =
        parisiRecursionMean f A (r - p) (fun q => ζ (p + q)) (fun q => δ (p + q)) (Z(x, p) θ) := by
  have hZ : Measurable fun θ : Fin r → T => A (Z(x, r) θ) :=
    hA.comp (measurable_const.add (Finset.measurable_fun_sum _ fun i _ =>
      ((measurable_pi_apply i).comp (hΘ r)).const_mul _))
  induction n with
  | zero =>
    rintro p rfl θ
    simp only [add_zero, Nat.sub_self, parisiRecursionMean_zero]
    exact prefixCondMean_last τ _ _ θ
  | succ n ih =>
    intro p hp θ
    rw [prefixCondMean_eq_integral_snoc τ hZ (fun _ => hC _) (by omega : p < r)]
    simp only [ih (p + 1) (by omega)]
    have hr : r - p = r - (p + 1) + 1 := by omega
    rw [hr, parisiRecursionMean_succ]
    have hm : Measurable (parisiRecursionMean f A (r - (p + 1)) (fun q => ζ (p + 1 + q))
      fun q => δ (p + 1 + q)) := measurable_parisiRecursionMean hf.continuous.measurable hA _ _ _
    have hm' : Measurable (F' p (Θ p θ)) := (hF' p).comp measurable_prodMk_left
    have e (a : ℕ → ℝ) : (fun q => a (p + (q + 1))) = fun q => a (p + 1 + q) :=
      funext fun q => congrArg a (by omega)
    simp only [add_zero]
    rw [e ζ, e δ, ← hτ p (by omega) (Θ p θ), integral_map hm'.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [hs, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
      Fin.val_last, add_assoc]

/-- **The second moments of the chain.** The second moment of the conditional mean of `A` at the end
of the chain, given the first `p` labels, is computed by the recursion: it is the mean up to the
level `p` of the square of the mean of `A` over the last `r - p` levels. -/
theorem prefixSecondMoment_comp_chain_eq_parisiRecursionMean (hf : LipschitzWith L f)
    (hF' : ∀ p, Measurable (uncurry (F' p))) (hΘ : ∀ p, Measurable (Θ p))
    (hs : ∀ p θ t, Θ (p + 1) (Fin.snoc θ t) = Fin.snoc (Θ p θ) (F' p (Θ p θ) t)) (x : ℝ)
    (hτ : ∀ p < r, ∀ θ : Fin p → ℝ, τ.map (F' p θ) = (gaussianReal 0 1).tilted fun y =>
      ζ p * U(p + 1) (x + ∑ i : Fin p, δ i * θ i + δ p * y))
    {A : ℝ → ℝ} (hA : Measurable A) {C : ℝ} (hC : ∀ y, |A y| ≤ C) (p : Fin (r + 1)) :
    prefixSecondMoment τ r (fun θ => A (Z(x, r) θ)) p = parisiRecursionMean U(p)
      (fun z => parisiRecursionMean f A (r - p) (fun q => ζ (p + q)) (fun q => δ (p + q)) z ^ 2)
        p ζ δ x := by
  have hp : (p : ℕ) ≤ r := Nat.lt_succ_iff.1 p.isLt
  rw [← integral_comp_chain_eq_parisiRecursionMean hf hF' hΘ hs x hτ p hp
    ((measurable_parisiRecursionMean hf.continuous.measurable hA _ _ _).pow_const 2) (C := C ^ 2)
    fun y => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_parisiRecursionMean_le f hC _ _ _ y) 2]
  exact integral_congr_ae (ae_of_all _ fun θ => congrArg (· ^ 2)
    (prefixCondMean_comp_chain_eq_parisiRecursionMean hF' hΘ hs x hf hτ hA hC (r - p) p
      (by omega) θ))

end Chain

end SpinGlasses
