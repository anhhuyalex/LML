/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.ForMathlib.Probability.ReplicaSeries
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.LeafPermutation
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import LeanMachineLearning.ForMathlib.Data.Fin.CommonPrefix
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadeLaw
import LeanMachineLearning.ForMathlib.Probability.HasLaw
import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.GaussianMarks

/-!
# The Bolthausen–Sznitman invariance of a Ruelle cascade

Let the children of the vertices of a Ruelle cascade have independent standard Gaussian labels, and
let `g α = ∑ i, δ i * leafLabel (η ω) α i` be the Gaussian field on the leaves with the increments
`δ i`. In the notation of Panchenko's book, `δ i ^ 2 = q (i + 1) - q i`. Multiply the weights of the
leaves by `exp (t * g α)`. Up to a random permutation of the leaves that preserves the tree, this
changes neither the law of the normalized weights nor the law of the field, after the field is
shifted by `t * b` with `b = ∑ i, δ i ^ 2 * ζ i`.

The permutation moves the labels together with the weights. Therefore the theorems here are for the
joint law of the weights and of all the labels on the paths, and not only for the field `g`.

## Main results

* `SpinGlasses.exists_perm_identDistrib_cascade_tilt`: Eq. (2.94), before the normalization.
* `SpinGlasses.exists_perm_identDistrib_cascade_gibbs_tilt`: Theorem 2.11.
* `SpinGlasses.integral_cascade_gibbs_tilt`: averages of a function of finitely many replicas.
* `SpinGlasses.integral_cascade_gibbs_prod_pow_tilt`: Lemma 2.5, for all exponents.
* `SpinGlasses.integral_cascade_gibbs_field`: Lemma 2.5 with one factor: the average of
  `F * (g (σ l₀) - t * b)` has mean zero.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.3, Lemma 2.5 and
  Theorem 2.11.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Fin
open scoped ENNReal NNReal

namespace SpinGlasses

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (r : ℕ) {ζ : ℕ → ℝ}
  {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} {η : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ}

/-- The weight of the leaf `α`, multiplied by `exp (t * g α)`, divided by the sum of these products
over all leaves. -/
scoped notation "gibbsWeight(" r ", " δ ", " t ", " u ", " η "; " α ")" => ENNReal.toReal
  ((∏ i : Fin r, leafLabel u α i) *
      ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, δ i * leafLabel η α i)) /
    ∑' β : Fin r → ℕ, (∏ i : Fin r, leafLabel u β i) *
      ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, δ i * leafLabel η β i)))

/-- The normalized weight of the leaf `α`. -/
scoped notation "cascadeWeight(" r ", " u "; " α ")" => ENNReal.toReal
  ((∏ i : Fin r, leafLabel u α i) / ∑' β : Fin r → ℕ, ∏ i : Fin r, leafLabel u β i)

section Permutation

variable (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
  (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(fun _ => gaussianReal 0 1)) P)
  (δ : ℕ → ℝ) (t : ℝ)

include hζ0 hζ1 h

/-- **Bolthausen–Sznitman invariance before the normalization** (Panchenko, Eq. (2.94)). There is a
random permutation `π` of the leaves that preserves the number of common vertices of two leaves,
such that the weights `w (π α) * exp (t * g (π α) - t ^ 2 * b / 2)` with the shifted labels
`η (π α) i - t * δ i * ζ i` have, jointly for all the leaves `α` and all the levels `i`, the law of
the weights `w α` with the labels `η α i`. -/
theorem exists_perm_identDistrib_cascade_tilt :
    ∃ π : Ω → Equiv.Perm (Fin r → ℕ), AEMeasurable (fun ω α => π ω α) P ∧
      (∀ ω α β, prefixOverlap (π ω α) (π ω β) = prefixOverlap α β) ∧
      IdentDistrib
        (fun ω α => ((∏ i, leafLabel (u ω) (π ω α) i) * ENNReal.ofReal (Real.exp
            (t * ∑ i : Fin r, δ i * leafLabel (η ω) (π ω α) i -
              t ^ 2 / 2 * ∑ i : Fin r, δ i ^ 2 * ζ i)),
          fun i : Fin r => leafLabel (η ω) (π ω α) i - t * δ i * ζ i))
        (fun ω α => (∏ i, leafLabel (u ω) α i, leafLabel (η ω) α)) P P := by
  obtain ⟨π, hπm, hπo, hπ⟩ := exists_perm_identDistrib_cascade_marks r hζ0 hζ1
    (X := fun p y => ENNReal.ofReal (Real.exp (t * δ p * (y - t * δ p * ζ p / 2))))
    (fun p => by fun_prop) (fun p _ => .of_forall fun y => ENNReal.ofReal_pos.2 (Real.exp_pos _))
    (Φ := fun p y => y - t * δ p * ζ p) (fun p => by fun_prop) (c := fun _ => 1) (by simp)
    (by simp) (τ' := fun _ => gaussianReal 0 1)
    (fun p _ => by simpa using gaussianReal_withDensity_cameronMartin_map_sub (ζ p) (t * δ p)) h
  have hG : Measurable fun (x : (Fin r → ℕ) → Fin r → ℝ≥0∞ × ℝ) α =>
      (∏ i, (x α i).1, fun i => (x α i).2) := by fun_prop
  have hz : Measurable fun (z : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ)) (α : Fin r → ℕ) (i : Fin r) =>
        (leafLabel z.1 α i, leafLabel z.2 α i) := by fun_prop
  refine ⟨π, hπm, hπo, ?_⟩
  convert (hπ.trans ((h.identDistrib HasLaw.id).comp hz).symm).comp hG using 1
  · funext ω α
    simp only [Function.comp_apply, Finset.prod_mul_distrib, Prod.mk.injEq, and_true, div_one]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine congrArg₂ (· * ·) rfl (congrArg (fun x => ENNReal.ofReal (Real.exp x)) ?_)
    exact Finset.sum_congr rfl fun i _ => by ring
  · rfl

/-- **The random permutation of the leaves** (Panchenko, Theorem 2.11). Let `G α` be the normalized
weights of a Ruelle cascade, and let `G_t α` be proportional to `G α * exp (t * g α)`. There is a
random permutation `π` of the leaves that preserves the number of common vertices,
`π α ∧ π β = α ∧ β`, such that the weights `G_t (π α)` with the shifted labels
`η (π α) i - t * δ i * ζ i` have, jointly for all the leaves `α` and all the levels `i`, the law of
the weights `G α` with the labels `η α i`. The shift of the labels shifts the field `g` by
`t * ∑ i, δ i ^ 2 * ζ i`. -/
theorem exists_perm_identDistrib_cascade_gibbs_tilt :
    ∃ π : Ω → Equiv.Perm (Fin r → ℕ), AEMeasurable (fun ω α => π ω α) P ∧
      (∀ ω α β, prefixOverlap (π ω α) (π ω β) = prefixOverlap α β) ∧
      IdentDistrib
        (fun ω α => (gibbsWeight(r, δ, t, u ω, η ω; π ω α),
          fun i : Fin r => leafLabel (η ω) (π ω α) i - t * δ i * ζ i))
        (fun ω α => (cascadeWeight(r, u ω; α), leafLabel (η ω) α)) P P := by
  obtain ⟨π, hπm, hπo, hπ⟩ := exists_perm_identDistrib_cascade_tilt r hζ0 hζ1 h δ t
  have hN : Measurable fun (x : (Fin r → ℕ) → ℝ≥0∞ × (Fin r → ℝ)) α =>
      (((x α).1 / ∑' β, (x β).1).toReal, (x α).2) := by fun_prop
  refine ⟨π, hπm, hπo, ?_⟩
  convert hπ.comp hN using 1
  · funext ω α
    simp only [Function.comp_apply, Prod.mk.injEq, and_true]
    simp only [Real.exp_sub, div_eq_mul_inv (Real.exp _), ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← mul_assoc, ENNReal.tsum_mul_right]
    rw [ENNReal.mul_div_mul_right _ _ (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top]
    exact congrArg (fun x => ENNReal.toReal (_ / x)) ((π ω).tsum_eq _).symm
  · rfl

end Permutation

section Replicas

variable {K : Type*} [Fintype K]
  (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
  (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(fun _ => gaussianReal 0 1)) P)
  (δ : ℕ → ℝ) (t : ℝ)

include hζ0 hζ1 h

/-- **Averages of functions of the replicas.** Let `H` be a function of the numbers of common
vertices of finitely many replicas `σ k`, `k ∈ K`, and of the labels on the paths to the replicas.
Suppose that the first moments of `H` are bounded, uniformly in the choice of the replicas. Then the
average of `H` with respect to the weights `G_t`, with the shifted labels, converges absolutely
almost surely, is integrable, and has the same expectation as the average of `H` with respect to the
weights `G`, with the labels. This expectation is zero if `H` has mean zero for every choice of the
replicas. -/
theorem integral_cascade_gibbs_tilt {H : (K → K → Fin (r + 1)) → (K → Fin r → ℝ) → ℝ}
    (hH : ∀ Q, Measurable (H Q)) {C : ℝ≥0∞} (hCt : C ≠ ∞)
    (hC : ∀ α : K → Fin r → ℕ, ∫⁻ ω, ‖H (fun k l => prefixOverlap (α k) (α l))
      fun k => leafLabel (η ω) (α k)‖ₑ ∂P ≤ C) :
    (∀ᵐ ω ∂P, Summable fun σ : K → Fin r → ℕ => (∏ k, gibbsWeight(r, δ, t, u ω, η ω; σ k)) *
      H (fun k l => prefixOverlap (σ k) (σ l))
        fun k i => leafLabel (η ω) (σ k) i - t * δ i * ζ i) ∧
    Integrable (fun ω => ∑' σ : K → Fin r → ℕ, (∏ k, gibbsWeight(r, δ, t, u ω, η ω; σ k)) *
      H (fun k l => prefixOverlap (σ k) (σ l))
        fun k i => leafLabel (η ω) (σ k) i - t * δ i * ζ i) P ∧
    ∫ ω, ∑' σ : K → Fin r → ℕ, (∏ k, gibbsWeight(r, δ, t, u ω, η ω; σ k)) *
      H (fun k l => prefixOverlap (σ k) (σ l))
        (fun k i => leafLabel (η ω) (σ k) i - t * δ i * ζ i) ∂P =
      ∫ ω, ∑' σ : K → Fin r → ℕ, (∏ k, cascadeWeight(r, u ω; σ k)) *
        H (fun k l => prefixOverlap (σ k) (σ l)) (fun k => leafLabel (η ω) (σ k)) ∂P ∧
    ((∀ α : K → Fin r → ℕ, ∫ ω, H (fun k l => prefixOverlap (α k) (α l))
        (fun k => leafLabel (η ω) (α k)) ∂P = 0) →
      ∫ ω, ∑' σ : K → Fin r → ℕ, (∏ k, gibbsWeight(r, δ, t, u ω, η ω; σ k)) *
        H (fun k l => prefixOverlap (σ k) (σ l))
          (fun k i => leafLabel (η ω) (σ k) i - t * δ i * ζ i) ∂P = 0) := by
  have := h.isProbabilityMeasure
  obtain ⟨π, -, hπo, hπ⟩ := exists_perm_identDistrib_cascade_gibbs_tilt r hζ0 hζ1 h δ t
  have hw : Measurable fun (v : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) (α : Fin r → ℕ) =>
      cascadeWeight(r, v; α) := by fun_prop
  have hl : Measurable fun (v : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ) (α : Fin r → ℕ) =>
      leafLabel v α := by fun_prop
  have hind : IndepFun (fun ω α => cascadeWeight(r, u ω; α)) (fun ω (α : Fin r → ℕ) =>
      leafLabel (η ω) α) P := h.fst_snd_indepFun_of_prod.2.2.comp hw hl
  exact integral_tsum_prod_mul_of_perm (κ := fun α β : Fin r → ℕ => prefixOverlap α β)
    (V := fun ω α => gibbsWeight(r, δ, t, u ω, η ω; α))
    (y := fun ω α (i : Fin r) => leafLabel (η ω) α i - t * δ i * ζ i) hπo hπ hH hind
    (.of_forall fun ω => tsum_enorm_toReal_div_tsum_le_one _) hCt hC

end Replicas

section Field

variable {δ : ℕ → ℝ}

/-- The field `g α` on the leaves is a centred Gaussian variable with variance `∑ i, δ i ^ 2`. -/
theorem hasLaw_leafField (hη : HasLaw η labelLaw(fun _ => gaussianReal 0 1) P) (α : Fin r → ℕ) :
    HasLaw (fun ω => ∑ i : Fin r, δ i * leafLabel (η ω) α i)
      (gaussianReal 0 (∑ i : Fin r, δ i ^ 2).toNNReal) P :=
  HasLaw.comp (Y := fun x : Fin r → ℝ => ∑ i : Fin r, δ i * x i)
    ⟨(by fun_prop : Measurable _).aemeasurable, by
      simpa only [dotProduct, ← sq] using map_dotProduct_pi_gaussianReal fun i : Fin r => δ i⟩
    (hasLaw_leafLabel (τ := fun _ => gaussianReal 0 1) hη α)

/-- The mixed moments of the field `g` are bounded, uniformly in the leaves. -/
theorem exists_lintegral_prod_pow_leafField_le {K : Type*} [Fintype K]
    (hη : HasLaw η labelLaw(fun _ => gaussianReal 0 1) P) (e : K → ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ α : K → Fin r → ℕ,
      ∫⁻ ω, ∏ k, ‖∑ i : Fin r, δ i * leafLabel (η ω) (α k) i‖ₑ ^ e k ∂P ≤ C := by
  have := hη.isProbabilityMeasure
  have hlaw := hasLaw_leafField (δ := δ) r hη
  have hmom : ∫⁻ x, ‖x‖ₑ ^ (∑ k, e k) ∂gaussianReal 0 (∑ i : Fin r, δ i ^ 2).toNNReal ≠ ∞ := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := (∑ i : Fin r, δ i ^ 2).toNNReal)
      (((∑ k, e k : ℕ) : ℝ≥0))).integrable_norm_pow'
    simpa [eNorm_pow] using h.2.ne
  exact exists_lintegral_prod_pow_enorm_le hlaw e hmom

end Field

section Moments

variable {K : Type*} [Fintype K]
  (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
  (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(fun _ => gaussianReal 0 1)) P)
  (δ : ℕ → ℝ) (t : ℝ) (F : (K → K → Fin (r + 1)) → ℝ)

include hζ0 hζ1 h

/-- **Lemma 2.5 of Panchenko, Eq. (2.73), for all exponents.** Let `b = ∑ i, δ i ^ 2 * ζ i`. For
every function `F` of the numbers of common vertices of the replicas and all exponents `e k`,
`E ⟨F ∏ k, (g (σ k) - t * b) ^ e k⟩_t = E ⟨F ∏ k, g (σ k) ^ e k⟩`.
The series on the left converges absolutely almost surely and is integrable. -/
theorem integral_cascade_gibbs_prod_pow_tilt (e : K → ℕ) :
    (∀ᵐ ω ∂P, Summable fun σ : K → Fin r → ℕ => (∏ k, gibbsWeight(r, δ, t, u ω, η ω; σ k)) *
      (F (fun k l => prefixOverlap (σ k) (σ l)) * ∏ k, (∑ i : Fin r, δ i *
        leafLabel (η ω) (σ k) i - t * ∑ i : Fin r, δ i ^ 2 * ζ i) ^ e k)) ∧
    Integrable (fun ω => ∑' σ : K → Fin r → ℕ, (∏ k, gibbsWeight(r, δ, t, u ω, η ω; σ k)) *
      (F (fun k l => prefixOverlap (σ k) (σ l)) * ∏ k, (∑ i : Fin r, δ i *
        leafLabel (η ω) (σ k) i - t * ∑ i : Fin r, δ i ^ 2 * ζ i) ^ e k)) P ∧
    ∫ ω, ∑' σ : K → Fin r → ℕ, (∏ k, gibbsWeight(r, δ, t, u ω, η ω; σ k)) *
      (F (fun k l => prefixOverlap (σ k) (σ l)) * ∏ k, (∑ i : Fin r, δ i *
        leafLabel (η ω) (σ k) i - t * ∑ i : Fin r, δ i ^ 2 * ζ i) ^ e k) ∂P =
    ∫ ω, ∑' σ : K → Fin r → ℕ, (∏ k, cascadeWeight(r, u ω; σ k)) *
      (F (fun k l => prefixOverlap (σ k) (σ l)) * ∏ k, (∑ i : Fin r, δ i *
        leafLabel (η ω) (σ k) i) ^ e k) ∂P := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun Q => ‖F Q‖₊
  obtain ⟨C, hC, hCe⟩ := exists_lintegral_prod_pow_leafField_le (δ := δ) r
    h.fst_snd_indepFun_of_prod.2.1 e
  have key := integral_cascade_gibbs_tilt r hζ0 hζ1 h δ t (C := M * C)
    (H := fun Q y => F Q * ∏ k, (∑ i : Fin r, δ i * y k i) ^ e k) (fun Q => by fun_prop)
    (ENNReal.mul_ne_top (by simp) hC) fun α => by
      refine le_trans ?_ (mul_le_mul_right (hCe α) _)
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_mono fun ω => ?_
      have hF := ENNReal.coe_le_coe.2 (hM fun k l => prefixOverlap (α k) (α l))
      simpa only [eNorm_eq_nnNorm, nnNorm_mul, nnNorm_prod, nnNorm_pow, ENNReal.coe_mul,
        ENNReal.ofNNReal_finsetProd, ENNReal.coe_pow] using mul_le_mul_left hF _
  have e (y : Fin r → ℝ) : ∑ i : Fin r, δ i * (y i - t * δ i * ζ i) =
      ∑ i : Fin r, δ i * y i - t * ∑ i : Fin r, δ i ^ 2 * ζ i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e] at key
  exact ⟨key.1, key.2.1, key.2.2.1⟩

/-- **Lemma 2.5 with one factor.** For a function `F` of the numbers of common vertices of the
replicas and one of the replicas `k₀`, the average of `F * (g (σ k₀) - t * b)` with respect to the
weights `G_t`, where `b = ∑ i, δ i ^ 2 * ζ i`, converges absolutely almost surely, is integrable and
has mean zero. -/
theorem integral_cascade_gibbs_field (k₀ : K) :
    (∀ᵐ ω ∂P, Summable fun σ : K → Fin r → ℕ => (∏ k, gibbsWeight(r, δ, t, u ω, η ω; σ k)) *
      (F (fun k l => prefixOverlap (σ k) (σ l)) *
        (∑ i : Fin r, δ i * leafLabel (η ω) (σ k₀) i - t * ∑ i : Fin r, δ i ^ 2 * ζ i))) ∧
    Integrable (fun ω => ∑' σ : K → Fin r → ℕ, (∏ k, gibbsWeight(r, δ, t, u ω, η ω; σ k)) *
      (F (fun k l => prefixOverlap (σ k) (σ l)) *
        (∑ i : Fin r, δ i * leafLabel (η ω) (σ k₀) i - t * ∑ i : Fin r, δ i ^ 2 * ζ i))) P ∧
    ∫ ω, ∑' σ : K → Fin r → ℕ, (∏ k, gibbsWeight(r, δ, t, u ω, η ω; σ k)) *
      (F (fun k l => prefixOverlap (σ k) (σ l)) *
        (∑ i : Fin r, δ i * leafLabel (η ω) (σ k₀) i - t * ∑ i : Fin r, δ i ^ 2 * ζ i)) ∂P =
      0 := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun Q => ‖F Q‖₊
  have hlaw := hasLaw_leafField (δ := δ) r h.fst_snd_indepFun_of_prod.2.1
  have key := integral_cascade_gibbs_tilt r hζ0 hζ1 h δ t
    (H := fun Q y => F Q * ∑ i : Fin r, δ i * y k₀ i) (fun Q => by fun_prop)
    (C := M * ∫⁻ x, ‖x‖ₑ ∂gaussianReal 0 (∑ i : Fin r, δ i ^ 2).toNNReal)
    (ENNReal.mul_ne_top (by simp) (IsGaussian.integrable_id.2.ne)) fun α => by
      rw [← (hlaw (α k₀)).lintegral_comp (by fun_prop), ← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_mono fun ω => ?_
      rw [eNorm_mul]
      exact mul_le_mul_left (ENNReal.coe_le_coe.2 (hM _)) _
  have e (y : Fin r → ℝ) : ∑ i : Fin r, δ i * (y i - t * δ i * ζ i) =
      ∑ i : Fin r, δ i * y i - t * ∑ i : Fin r, δ i ^ 2 * ζ i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e] at key
  refine ⟨key.1, key.2.1, key.2.2.2 fun α => ?_⟩
  rw [integral_const_mul, (hlaw (α k₀)).integral_eq, integral_id_gaussianReal, mul_zero]

end Moments

end SpinGlasses
