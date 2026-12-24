/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiLevyConvergence
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.GaussianApproximation
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# The infinite-width limit of deep linear networks

The joint law of the outputs on a batch converges weakly to a centred Gaussian law as soon as
`∏ (1 + 2 / n) → 1`, where `n` runs over the hidden widths. The depth, the hyperparameters, the
inputs and the input dimension may change along the filter, and the filter is arbitrary. In
particular the depth `L` may grow with the width `n` as long as `L / n → 0`.

## Main results

* `NeuralNetwork.MLPShape.tendstoInDistribution_eval_linear_batch`: the limit on a batch.
* `NeuralNetwork.MLPShape.tendstoInDistribution_eval_linear`: the limit on one input.
* `NeuralNetwork.tendsto_prod_one_add_div_of_tendsto_length_div`: for hidden layers of equal width
  the hypothesis on the widths is `h / n → 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped NNReal Topology Kronecker

namespace NeuralNetwork

variable {A I : Type*} {l : Filter I}

/-- A limit of covariance matrices of deep linear networks is positive semidefinite. -/
theorem posSemidef_of_tendsto_layerVariance [Finite A] [l.NeBot] {m : I → ℕ}
    (D : ∀ i, A → Fin (m i) → ℝ) (p : I → ℕ → InitHyperparams) (h : I → ℕ) {C : Matrix A A ℝ}
    (hcov : ∀ a b, Tendsto (fun i => layerVariance (p i) (normalizedGram (D i) a b) 1 (h i)) l
      (𝓝 (C a b))) : C.PosSemidef := by
  have := Fintype.ofFinite A
  refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun x => ?_⟩
  · ext a b
    refine tendsto_nhds_unique (hcov b a) ((hcov a b).congr fun i => ?_)
    rw [(normalizedGram_symm (D i)).apply]
  · have h1 : Tendsto (fun i => linearFormVariance (p i) (h i) (D i) fun a (_ : Unit) => x a) l
        (𝓝 (∑ a, ∑ b, x a * x b * C a b)) := by
      simp only [linearFormVariance_def, Finset.univ_unique, Finset.sum_singleton]
      exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => (hcov a b).const_mul _
    refine (ge_of_tendsto' h1 fun i => linearFormVariance_nonneg _ _ _ _).trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

variable [Fintype A]

/-- For `h i` hidden layers of equal width `w i` the hypothesis on the widths in the limit theorems
is `h i / w i → 0`. -/
theorem tendsto_prod_one_add_div_of_tendsto_length_div {h w : I → ℕ}
    (hw : Tendsto (fun i => (h i : ℝ) / w i) l (𝓝 0)) :
    Tendsto (fun i => ((List.replicate (h i) (w i)).map fun k : ℕ => 1 + 2 / (k : ℝ)).prod) l
      (𝓝 1) := by
  have h1 : Tendsto (fun i => Real.exp (2 * ((h i : ℝ) / w i))) l (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp (hw.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun i => one_le_prod_one_add_div _) fun i => ?_
  rw [List.map_replicate, List.prod_replicate, mul_div_left_comm, Real.exp_natCast_mul, add_comm]
  exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _

namespace MLPShape

variable {n : ℕ} {m : I → ℕ} (S : ∀ i, MLPShape (m i) n) (p : I → ℕ → InitHyperparams)

/-- The characteristic functions converge when the variances of the linear forms converge. -/
theorem tendsto_integral_cos_eval_linear (D : ∀ i, A → Fin (m i) → ℝ) (t : A → Fin n → ℝ) {u : ℝ}
    (hS : ∀ᶠ i in l, ∀ k ∈ (S i).hiddenWidths, 0 < k)
    (hprod : Tendsto (fun i => ((S i).hiddenWidths.map fun k : ℕ => 1 + 2 / (k : ℝ)).prod) l (𝓝 1))
    (hu : Tendsto (fun i => linearFormVariance (p i) (S i).hiddenWidths.length (D i) t) l (𝓝 u)) :
    Tendsto (fun i => ∫ θ, Real.cos (∑ a, ∑ j, t a j * (S i).eval id θ (D i a) j)
      ∂(S i).gaussianInit ((S i).layerwiseHyperparams (p i))) l (𝓝 (Real.exp (-(u / 2)))) := by
  have h1 : Tendsto (fun i => Real.exp (-(linearFormVariance (p i) (S i).hiddenWidths.length (D i) t
      / 2))) l (𝓝 (Real.exp (-(u / 2)))) :=
    (Real.continuous_exp.tendsto _).comp (hu.div_const 2).neg
  have h2 := ((hu.pow 2).div_const 8).mul (hprod.sub_const 1)
  rw [sub_self, mul_zero] at h2
  have h3 : Tendsto (fun i => ∫ θ, Real.cos (∑ a, ∑ j, t a j * (S i).eval id θ (D i a) j)
      ∂(S i).gaussianInit ((S i).layerwiseHyperparams (p i)) - Real.exp (-(linearFormVariance (p i)
        (S i).hiddenWidths.length (D i) t / 2))) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_ <;>
      filter_upwards [hS] with i hi
    · exact ((S i).integral_cos_eval_linear_sub_mem_Icc (p i) hi (D i) t).1
    · exact ((S i).integral_cos_eval_linear_sub_mem_Icc (p i) hi (D i) t).2
  simpa using h3.add h1

omit [Fintype A] in
theorem measurable_eval_linear_batch {m : ℕ} (S : MLPShape m n) (D : A → Fin m → ℝ) :
    Measurable fun θ (q : A × Fin n) => S.eval id θ (D q.1) q.2 :=
  measurable_pi_iff.2 fun q => (measurable_pi_apply q.2).comp
    ((S.measurable_eval measurable_id).comp (measurable_id.prodMk measurable_const))

/-- The characteristic function of the joint law of the outputs on a batch. -/
theorem charFun_map_eval_linear_batch {m : ℕ} (S : MLPShape m n) (p : ℕ → InitHyperparams)
    (D : A → Fin m → ℝ) (t : EuclideanSpace ℝ (A × Fin n)) :
    charFun (((S.gaussianInit (S.layerwiseHyperparams p)).map fun θ (q : A × Fin n) =>
        S.eval id θ (D q.1) q.2).map (WithLp.toLp 2)) t =
      (∫ θ, Real.cos (∑ a, ∑ j, t (a, j) * S.eval id θ (D a) j)
        ∂S.gaussianInit (S.layerwiseHyperparams p) : ℝ) := by
  rw [charFun_apply, Measure.map_map (by fun_prop) (S.measurable_eval_linear_batch D),
    integral_map ((WithLp.measurable_toLp 2 _).comp (S.measurable_eval_linear_batch D)).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)),
    ← S.integral_cexp_eval_linear p D fun a j => t (a, j)]
  congr 1
  ext θ
  congr 3
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  rfl

/-- The characteristic function of the Gaussian law with independent output neurons. -/
theorem charFun_multivariateGaussian_kronecker_one [DecidableEq A] {C : Matrix A A ℝ}
    (hC : (C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) (t : EuclideanSpace ℝ (A × Fin n)) :
    charFun (((multivariateGaussian 0 (C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))).map
        fun z (q : A × Fin n) => z q).map (WithLp.toLp 2)) t =
      (Real.exp (-((∑ j, ∑ a, ∑ b, t (a, j) * t (b, j) * C a b) / 2)) : ℝ) := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  refine (congrArg (charFun · t) (Measure.map_id (μ := multivariateGaussian 0 _))).trans ?_
  rw [charFun_multivariateGaussian hC]
  have h : t.ofLp ⬝ᵥ (C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec t.ofLp =
      ∑ j, ∑ a, ∑ b, t (a, j) * t (b, j) * C a b := by
    simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  rw [h]
  simp

/-- The limit on a batch along a countably generated filter. -/
private theorem tendsto_map_eval_linear_batch [DecidableEq A] [l.IsCountablyGenerated]
    (D : ∀ i, A → Fin (m i) → ℝ) {C : Matrix A A ℝ}
    (hC : (C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hS : ∀ᶠ i in l, ∀ k ∈ (S i).hiddenWidths, 0 < k)
    (hprod : Tendsto (fun i => ((S i).hiddenWidths.map fun k : ℕ => 1 + 2 / (k : ℝ)).prod) l (𝓝 1))
    (hcov : ∀ a b, Tendsto (fun i => layerVariance (p i) (normalizedGram (D i) a b) 1
      (S i).hiddenWidths.length) l (𝓝 (C a b))) :
    Tendsto (β := ProbabilityMeasure (A × Fin n → ℝ)) (fun i =>
      (((S i).gaussianInit ((S i).layerwiseHyperparams (p i))).map fun θ (q : A × Fin n) =>
        (S i).eval id θ (D i q.1) q.2).toProbabilityMeasure) l
      (𝓝 ((multivariateGaussian 0 (C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))).map
        fun z (q : A × Fin n) => z q).toProbabilityMeasure) := by
  refine ProbabilityMeasure.tendsto_pi_iff_tendsto_charFun.2 fun t => ?_
  have h1 := charFun_multivariateGaussian_kronecker_one hC t
  have h2 := fun i => (S i).charFun_map_eval_linear_batch (p i) (D i) t
  refine Tendsto.congr (fun i => (h2 i).symm) ?_
  refine (((Complex.continuous_ofReal.tendsto _).comp (tendsto_integral_cos_eval_linear S p D
    (fun a j => t (a, j)) hS hprod ?_)).trans (le_of_eq (congrArg 𝓝 h1.symm)))
  simp only [linearFormVariance_def]
  exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
    (hcov a b).const_mul _

/-- **The infinite-width limit on a batch.** The joint law of the outputs on a finite batch
converges weakly to the centred Gaussian law with independent output neurons and covariance `C` over
the batch, when `∏ (1 + 2 / n) → 1` over the hidden widths `n` and the covariances converge to `C`.
The depth, the hyperparameters, the inputs and the input dimension may vary, and the filter is
arbitrary. -/
theorem tendstoInDistribution_eval_linear_batch [DecidableEq A] (D : ∀ i, A → Fin (m i) → ℝ)
    {C : Matrix A A ℝ} (hS : ∀ᶠ i in l, ∀ k ∈ (S i).hiddenWidths, 0 < k)
    (hprod : Tendsto (fun i => ((S i).hiddenWidths.map fun k : ℕ => 1 + 2 / (k : ℝ)).prod) l (𝓝 1))
    (hcov : ∀ a b, Tendsto (fun i => layerVariance (p i) (normalizedGram (D i) a b) 1
      (S i).hiddenWidths.length) l (𝓝 (C a b))) :
    TendstoInDistribution (fun i θ (q : A × Fin n) => (S i).eval id θ (D i q.1) q.2) l
      (fun z q => z q) (fun i => (S i).gaussianInit ((S i).layerwiseHyperparams (p i)))
      (multivariateGaussian 0 (C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  refine ⟨fun i => ((S i).measurable_eval_linear_batch (D i)).aemeasurable, by fun_prop, ?_⟩
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hC := posSemidef_of_tendsto_layerVariance D p (fun i => (S i).hiddenWidths.length) hcov
  let d : I → ℝ × (A → A → ℝ) := fun i =>
    (((S i).hiddenWidths.map fun k : ℕ => 1 + 2 / (k : ℝ)).prod,
    fun a b => layerVariance (p i) (normalizedGram (D i) a b) 1 (S i).hiddenWidths.length)
  have hd : l ≤ comap d (𝓝 (1, fun a b => C a b)) ⊓ 𝓟 {i | ∀ k ∈ (S i).hiddenWidths, 0 < k} :=
    le_inf (tendsto_iff_comap.1 (hprod.prodMk_nhds
      (tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => hcov a b))) (le_principal_iff.2 hS)
  have hd' : Tendsto d (comap d (𝓝 (1, fun a b => C a b)) ⊓
      𝓟 {i | ∀ k ∈ (S i).hiddenWidths, 0 < k}) (𝓝 (1, fun a b => C a b)) :=
    tendsto_comap.mono_left inf_le_left
  refine (tendsto_map_eval_linear_batch S p D (hC.kronecker Matrix.PosSemidef.one)
    (mem_inf_of_right (mem_principal_self _)) ((continuous_fst.tendsto _).comp hd')
      fun a b => ?_).mono_left hd
  exact ((continuous_apply_apply a b).tendsto _).comp ((continuous_snd.tendsto _).comp hd')

/-- **The infinite-width limit on one input.** The law of the output converges weakly to that of
independent centred Gaussian variables of variance `v`, when `∏ (1 + 2 / n) → 1` over the hidden
widths `n` and the variances converge to `v`. -/
theorem tendstoInDistribution_eval_linear (x : ∀ i, Fin (m i) → ℝ) {v : ℝ≥0}
    (hS : ∀ᶠ i in l, ∀ k ∈ (S i).hiddenWidths, 0 < k)
    (hprod : Tendsto (fun i => ((S i).hiddenWidths.map fun k : ℕ => 1 + 2 / (k : ℝ)).prod) l (𝓝 1))
    (hv : Tendsto (fun i => layerVariance (p i) ((∑ j, x i j ^ 2) / m i) 1
      (S i).hiddenWidths.length) l (𝓝 v)) :
    TendstoInDistribution (fun i θ => (S i).eval id θ (x i)) l (fun z => z)
      (fun i => (S i).gaussianInit ((S i).layerwiseHyperparams (p i)))
      (Measure.pi fun _ : Fin n => gaussianReal 0 v) := by
  have h := (tendstoInDistribution_eval_linear_batch S p (fun i (_ : Unit) => x i)
    (C := fun _ _ => (v : ℝ)) hS hprod fun _ _ => by
      simpa [normalizedGram_apply, sq] using hv).continuous_comp
        (g := fun z (j : Fin n) => z ((), j)) (by fun_prop)
  refine ⟨h.forall_aemeasurable, by fun_prop, ?_⟩
  have hC : (Matrix.of fun _ _ : Unit => (v : ℝ)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal fun _ => ((v : ℝ≥0) : ℝ) := by
    ext q r
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Prod.ext_iff]
  have hlaw : (multivariateGaussian 0 ((Matrix.of fun _ _ : Unit => (v : ℝ)) ⊗ₖ
      (1 : Matrix (Fin n) (Fin n) ℝ))).map ((fun z (j : Fin n) => z ((), j)) ∘
        fun z (q : Unit × Fin n) => z q) = Measure.pi fun _ : Fin n => gaussianReal 0 v := by
    have h1 := Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : Unit × Fin n => gaussianReal 0 v) (f := fun j : Fin n => ((), j))
      (Prod.mk_right_injective ())
    rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi] at h1
    rw [hC, multivariateGaussian_diagonal_eq_map_pi, Measure.map_map (by fun_prop) (by fun_prop)]
    exact h1
  exact h.tendsto.trans (le_of_eq (congrArg 𝓝 (Subtype.ext (hlaw.trans Measure.map_id.symm))))

/-- **Fixed depth and hidden layers of equal width.** For `h` hidden layers of width `w → ∞` with
constant hyperparameters and without biases, the limiting variance is `C_W ^ (h + 1) ‖x‖² / m`. -/
theorem tendstoInDistribution_eval_linear_constantHiddenShape {m : ℕ} (h : ℕ) (q : InitHyperparams)
    (hq : q.biasVariance = 0) (x : Fin m → ℝ) :
    TendstoInDistribution (fun (w : ℕ) θ => (constantHiddenShape m n w h).eval id θ x) atTop
      (fun z => z) (fun w => (constantHiddenShape m n w h).gaussianInit
        ((constantHiddenShape m n w h).layerwiseHyperparams fun _ => q))
      (Measure.pi fun _ : Fin n => gaussianReal 0
        (q.weightVariance ^ (h + 1) * ((∑ i, ‖x i‖₊ ^ 2) / m))) := by
  refine tendstoInDistribution_eval_linear (fun w => constantHiddenShape m n w h) (fun _ _ => q)
    (fun _ => x) ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with w hw k hk
    rw [hiddenWidths_constantHiddenShape] at hk
    rwa [List.eq_of_mem_replicate hk]
  · simp only [hiddenWidths_constantHiddenShape]
    exact tendsto_prod_one_add_div_of_tendsto_length_div
      (tendsto_const_div_atTop_nhds_zero_nat (h : ℝ))
  · simp only [hiddenWidths_constantHiddenShape, List.length_replicate,
      layerVariance_eq_prod _ _ _ fun _ _ => hq]
    simp [Real.norm_eq_abs, sq_abs]

end MLPShape

end NeuralNetwork

end

end
