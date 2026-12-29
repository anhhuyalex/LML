/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.NTK.Training.TwoLayer.CrossKernel
public import LeanMachineLearning.Optimization.NTK.Training.TwoLayer.InitializationEvents
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.ConvergenceInMeasureCalculus
import LeanMachineLearning.ForMathlib.Probability.SlutskyTightness
import LeanMachineLearning.Optimization.NTK.Foundations.Concentration
import LeanMachineLearning.Optimization.NTK.Foundations.MatrixUtil
import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.Bootstrap
import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.Convergence
import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.Dynamics
import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.KernelStability
import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.LinearDynamics
import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.ODEStability
import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.TestPrediction
import LeanMachineLearning.Optimization.NTK.Training.TwoLayer.Concentration
import LeanMachineLearning.Optimization.NTK.Training.TwoLayer.FiniteHorizon
import LeanMachineLearning.Optimization.NTK.Training.TwoLayer.JointInit

/-!
# Training limits of the two-layer network: predictions and weak limits

train-test cross-kernel and finite-horizon: the trained residual and the test prediction follow
their closed-form
matrix-exponential predictors in probability, at fixed times and uniformly in time under a gap, and
converge to the ridgeless kernel-regression interpolant; plus the fixed-time weak limits of the
trained residual and outputs.

## Main results and proof outline

- `tendsto_measure_kernel_drift_finite_horizon`,
  `tendstoInDistribution_trainingResidual_matrix_exp`,
  `tendstoInDistribution_trainingOutputs_matrix_exp` : Finite-horizon kernel
  stationarity in probability and fixed-time weak limits of the trained residual and predictions
  (`exp(-(t / m) K_∞) (G - y)` and `y + exp(-(t / m) K_∞) (G - y)`), with no spectral gap.

See `LeanMachineLearning.Optimization.NTK.Training.TwoLayer` for the overview of the whole
development.
-/

namespace NTK

open ConvexOpt MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace Matrix Matrix.Norms.Frobenius

attribute [local instance]
  Matrix.frobeniusNormedAddCommGroup
  Matrix.frobeniusNormedSpace

@[expose] public section

/-- A small positive number `e ≤ 1` with `a e ≤ ε`. -/
private lemma exists_pos_le_one_mul_le {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ a * e ≤ ε := by
  obtain ⟨e, he, h⟩ := exists_pos_mul_lt hε a
  exact ⟨min 1 e, lt_min one_pos he, min_le_left _ _,
    (mul_le_mul_of_nonneg_left (min_le_right _ _) ha).trans h.le⟩

/-- An exponentially decaying quantity is at most `ε` from some nonnegative time on. -/
private lemma exists_nonneg_mul_exp_neg_le (B : ℝ) {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    ∃ S : ℝ, 0 ≤ S ∧ B * Real.exp (-ν * S) ≤ ε := by
  have h : Filter.Tendsto (fun S : ℝ => B * Real.exp (-ν * S)) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hν))).const_mul B
  obtain ⟨S, hS, hSε⟩ :=
    ((Filter.eventually_ge_atTop 0).and (h.eventually (gt_mem_nhds hε))).exists
  exact ⟨S, hS, hSε.le⟩

/-- **Actual residual vs. frozen matrix-exponential residual, in probability.** If the trajectories
`θ n p` solve the gradient-flow ODE for almost every initialization, then at each fixed time `t ≥ 0`
the trained residual `r_n(t)` and the frozen residual `exp(-(t / m) K_∞) r_n(0)` are asymptotically
equal: for every `ε₀ > 0`, `𝒩(0,1)^{n×d} ⊗ 𝒩(0, I_n) {ε₀ ≤ ‖r_n(t) - exp(-(t / m) K_∞) r_n(0)‖} → 0`
(outer probability, as for `tendsto_measure_kernel_drift_finite_horizon`). No spectral gap is
assumed. -/
theorem tendsto_measure_residual_sub_matrix_exp_finite_horizon
    {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (φ : ℝ → ℝ) {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂)
    (X : Fin m → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) (ht : 0 ≤ t)
    (θ : ∀ n : ℕ, (Fin n → Fin d → ℝ) × (Fin n → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin (n * d + n)))
    (hθ_flow : ∀ n, ∀ᵐ p ∂((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d =>
        gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)),
      ForwardGFTrajectory (mseLoss (netFromParams φ n d)
        (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y) (packParams p.1 p.2) (θ n p))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Filter.Tendsto
      (fun n => ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n => gaussianReal 0 1)) {p | ε₀ ≤
        ‖trainingResidual (netFromParams φ n d)
            (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (θ n p t) -
          (WithLp.toLp 2 ((NormedSpace.exp (-(t / (m : ℝ)) • limitingFullNTKMatrix φ X)) *ᵥ
            (trainingResidual (netFromParams φ n d)
              (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (packParams p.1 p.2)).ofLp) :
            EuclideanSpace ℝ (Fin m))‖})
      Filter.atTop (nhds 0) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set Xs : Fin m → Fin d → ℝ := fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j
  have hφ := hact.differentiable
  obtain ⟨hL2, hL2mul, hdL2, hdL2mul⟩ := activation_memLp_two hact (d := d)
  have hK_inf := dotProduct_mulVec_nonneg_of_posSemidef (limitingFullNTKMatrix_posSemidef φ X
    hφ.continuous.measurable (fun α => hL2 (Xs α)) (fun α => hdL2 (Xs α)))
  refine tendsto_measure_of_eventually_good_events hθ_flow fun c hc => ?_
  obtain ⟨R, freezeRate, N, hR, hrate, h⟩ := exists_measurableSet_finite_horizon_kernel_freeze hm φ
    hact X y t ht (δ := min 1 (c / 8)) (ε := c / 4) (lt_min one_pos (by positivity))
    (min_le_left _ _) (by positivity)
  -- Kernel error budget `e`, chosen so that `(1 / m) * (2 e) * R * t < ε₀`.
  obtain ⟨e, he, hlt⟩ := exists_pos_mul_lt hε₀ ((m : ℝ)⁻¹ * (2 * R) * t)
  filter_upwards [Filter.eventually_ge_atTop N, hrate.eventually (gt_mem_nhds he),
    (tendsto_initMeasure_empiricalNTKMatrix_ge_eps hm hd φ hφ X
      (fun α β => hL2mul (Xs α) (Xs β)) (fun α β => hdL2mul (Xs α) (Xs β)) he).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hc)))] with n hn hfr hU
  obtain ⟨E, hEm, hE, hEp⟩ := h n hn
  refine ⟨E ∩ {p | e ≤ ‖empiricalNTKMatrix (netFromParams φ n d) Xs (packParams p.1 p.2) -
    limitingFullNTKMatrix φ X‖}ᶜ, (measureReal_compl_inter_le _ _ _).trans
      ((add_le_add ?_ ?_).trans_eq (add_halves c)), ?_⟩
  · rw [probReal_compl_eq_one_sub hEm]
    linarith [min_le_right 1 (c / 8)]
  · rw [compl_compl]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hc).le hU.le
  rintro p ⟨hpE, hpU⟩ hflow hbad
  obtain ⟨hres0, hEK⟩ := hEp p hpE
  have hdiff : ∀ (u : ℝ) (β : Fin m), DifferentiableAt ℝ
      (fun θ' => netFromParams φ n d (Xs β) θ') (θ n p u) := fun u β =>
    (hasFDerivAt_netFromParams φ n d (Xs β) _ fun _ => hφ.differentiableAt).differentiableAt
  have happrox := residual_sub_matrix_exp_le
    (fun u => empiricalNTKMatrix (netFromParams φ n d) Xs (θ n p u)) (limitingFullNTKMatrix φ X)
    (fun u => trainingResidual (netFromParams φ n d) Xs y (θ n p u)) (T := t) (ε_K := e + e) ht hm'
    (continuousOn_trainingResidual_comp (netFromParams φ n d) Xs y
      (hflow.continuousOn.mono Set.Icc_subset_Ici_self) fun u _ => hdiff u)
    (fun u hu => gradient_flow_residual_vector_ode (netFromParams φ n d) Xs y u
      (hflow.ode u hu.1) (hdiff u))
    (fun u _ v => dotProduct_mulVec_nonneg_of_posSemidef (empiricalNTKMatrix_posSemidef _ _ _) v)
    hK_inf (fun u hu => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add ((hEK (θ n p) hflow u hu).trans hfr.le) (not_le.1 hpU).le)) t ⟨ht, le_rfl⟩
  simp only [hflow.init] at happrox
  refine (hbad.trans happrox).not_gt (lt_of_le_of_lt ?_ hlt)
  calc _ ≤ (m : ℝ)⁻¹ * ((e + e) * R) * t := by gcongr
    _ = _ := by ring

/-- `L (L⁻¹ v) = v` for an invertible matrix `L`. -/
private lemma mulVec_inv_mulVec {m : ℕ} {L : Matrix (Fin m) (Fin m) ℝ} (hL : IsUnit L)
    (v : Fin m → ℝ) : L *ᵥ (L⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hL),
    Matrix.one_mulVec]

/-- The error bound of `abs_inner_displacement_add_frozenPrediction_le`, linearly in the drifts:
with `g ≤ G` and `r ≤ R`, it is at most a constant times the sum of the Jacobian drift `j`, the
kernel drift `k` and the initialization error `e`. -/
private lemma frozenPrediction_error_le {t T a g G r R b j k e : ℝ} (hT : 0 ≤ T) (ht : t ≤ T)
    (ha : 0 ≤ a) (hG : 0 ≤ G) (hg0 : 0 ≤ g) (hg : g ≤ G) (hr0 : 0 ≤ r) (hr : r ≤ R)
    (hb : 0 ≤ b) (hj : 0 ≤ j) (hk : 0 ≤ k) (he : 0 ≤ e) :
    t * (a * (g * j * r + e * r + b * (a * ((k + e) * r) * T))) ≤
      (T * (a * (G * R)) + T * (a * R) + T * (a * (b * (a * R * T)))) * (j + k + e) := by
  have hR : 0 ≤ R := hr0.trans hr
  have h0 : 0 ≤ T * (a * (G * R)) * (k + e) + T * (a * R) * (j + k) +
      T * (a * (b * (a * R * T))) * j := by positivity
  calc _ ≤ T * (a * (G * j * R + e * R + b * (a * ((k + e) * R) * T))) := by gcongr
    _ ≤ _ := le_of_sub_nonneg (h0.trans_eq (by ring))

/-- **Frozen prediction on a window.** Let `L'` be a matrix whose leading block `L` is positive
semidefinite and invertible, and let `k_inf` be the last row of `L'` without its last entry. There
is a constant `A`, depending only on `L'`, `T` and `R`, such that for every model `f` and every
gradient flow on `[0, T]` with initial residual at most `R`, the linearized change of the prediction
at `xs` differs from the kernel prediction with `L` and `k_inf` by at most `A (j + k + e)`. Here `j`
and `k` bound the drifts of the Jacobian and of the training kernel, and `e ≤ 1` bounds the distance
between `L'` and the initial kernel of the extended dataset `(Xs, xs)`. -/
private lemma exists_frozenPrediction_window_bound {ι : Type*} {m : ℕ} (hm : 0 < m)
    (L' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {L : Matrix (Fin m) (Fin m) ℝ}
    (hL : L'.submatrix Fin.castSucc Fin.castSucc = L) (hLpsd : L.PosSemidef) (hLinv : IsUnit L)
    {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {P : ℕ} (f : ι → EuclideanSpace ℝ (Fin P) → ℝ) (Xs : Fin m → ι) (xs : ι)
      (y : EuclideanSpace ℝ (Fin m)) {θ₀ : EuclideanSpace ℝ (Fin P)}
      {θ_traj : ℝ → EuclideanSpace ℝ (Fin P)} {j k e : ℝ},
      ForwardGFTrajectory (mseLoss f Xs y) θ₀ θ_traj →
      (∀ (t : ℝ) (β : Fin m), DifferentiableAt ℝ (fun θ' => f (Xs β) θ') (θ_traj t)) →
      ‖trainingResidual f Xs y θ₀‖ ≤ R → e ≤ 1 →
      ‖empiricalNTKMatrix f (Fin.snoc (α := fun _ => ι) Xs xs : Fin (m + 1) → ι) θ₀ - L'‖ ≤ e →
      (∀ s ∈ Set.Icc 0 T, ‖outputJacobian f Xs (θ_traj s) - outputJacobian f Xs θ₀‖ ≤ j) →
      (∀ s ∈ Set.Icc 0 T,
        ‖empiricalNTKMatrix f Xs (θ_traj s) - empiricalNTKMatrix f Xs θ₀‖ ≤ k) →
      ∀ t ∈ Set.Icc 0 T, |⟪tangentFeature f xs θ₀, θ_traj t - θ₀⟫ +
        (L⁻¹ *ᵥ fun α => L' (Fin.last m) (Fin.castSucc α)) ⬝ᵥ
          ((trainingResidual f Xs y θ₀).ofLp -
            NormedSpace.exp (-(t / (m : ℝ)) • L) *ᵥ (trainingResidual f Xs y θ₀).ofLp)| ≤
        A * (j + k + e) := by
  set G := Real.sqrt (|L' (Fin.last m) (Fin.last m)| + 1)
  set b := ‖(WithLp.toLp 2 fun α => L' (Fin.last m) (Fin.castSucc α) : EuclideanSpace ℝ (Fin m))‖
  refine ⟨T * ((m : ℝ)⁻¹ * (G * R)) + T * ((m : ℝ)⁻¹ * R) +
    T * ((m : ℝ)⁻¹ * (b * ((m : ℝ)⁻¹ * R * T))), by positivity,
    fun {P} f Xs xs y {θ₀ θ_traj j k e} hflow hdiff hr he1 he hJ hK t ht => ?_⟩
  obtain ⟨hk, hg⟩ := norm_crossKernel_sub_le_and_norm_tangentFeature_le f Xs xs hm θ₀ L' he1 he
  have hK' : ∀ s ∈ Set.Icc 0 T, ‖empiricalNTKMatrix f Xs (θ_traj s) - L‖ ≤ k + e := fun s hs =>
    (norm_sub_le_norm_sub_add_norm_sub _ (empiricalNTKMatrix f Xs θ₀) _).trans
      (add_le_add (hK s hs)
        (hL ▸ (norm_empiricalNTKMatrix_sub_submatrix_le f Xs xs θ₀ L').trans he))
  refine (abs_inner_displacement_add_frozenPrediction_le f Xs y (Nat.cast_pos.2 hm) hflow hdiff _
    hT L hLpsd _ _ (mulVec_inv_mulVec hLinv _) hJ hK' hk t ht).trans
    (frozenPrediction_error_le hT ht.2 (by positivity) (Real.sqrt_nonneg _)
      (norm_nonneg _) hg (norm_nonneg _) hr
      (norm_nonneg _) ((norm_nonneg _).trans (hJ 0 ⟨le_rfl, hT⟩))
      ((norm_nonneg _).trans (hK 0 ⟨le_rfl, hT⟩)) ((norm_nonneg _).trans he))

/-- **Frozen prediction uniformly in time under a spectral gap.** In the situation of
`exists_frozenPrediction_window_bound`, suppose that `L` has Rayleigh quotient at least `lam > 0`
and that the residual decays at rate `ν ≤ lam / m`. Then for every `ε > 0` there is a constant `A`
such that the error is at most `A (j + k + e) + ε` at all times `t ≥ 0`, provided `j, e ≤ 1`. -/
private lemma exists_frozenPrediction_global_bound {ι : Type*} {m : ℕ} (hm : 0 < m)
    (L' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {L : Matrix (Fin m) (Fin m) ℝ}
    (hL : L'.submatrix Fin.castSucc Fin.castSucc = L) (hLpsd : L.PosSemidef) (hLinv : IsUnit L)
    {lam ν R ε : ℝ} (hlam : ∀ v : EuclideanSpace ℝ (Fin m), lam * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (L *ᵥ v.ofLp))
    (hν : 0 < ν) (hνlam : ν ≤ lam / m) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {P : ℕ} (f : ι → EuclideanSpace ℝ (Fin P) → ℝ) (Xs : Fin m → ι) (xs : ι)
      (y : EuclideanSpace ℝ (Fin m)) {θ₀ : EuclideanSpace ℝ (Fin P)}
      {θ_traj : ℝ → EuclideanSpace ℝ (Fin P)} {j k e : ℝ},
      ForwardGFTrajectory (mseLoss f Xs y) θ₀ θ_traj →
      (∀ (t : ℝ) (β : Fin m), DifferentiableAt ℝ (fun θ' => f (Xs β) θ') (θ_traj t)) →
      ‖trainingResidual f Xs y θ₀‖ ≤ R → j ≤ 1 → e ≤ 1 →
      ‖empiricalNTKMatrix f (Fin.snoc (α := fun _ => ι) Xs xs : Fin (m + 1) → ι) θ₀ - L'‖ ≤ e →
      (∀ s, 0 ≤ s → ‖outputJacobian f Xs (θ_traj s) - outputJacobian f Xs θ₀‖ ≤ j) →
      (∀ s, 0 ≤ s → ‖empiricalNTKMatrix f Xs (θ_traj s) - empiricalNTKMatrix f Xs θ₀‖ ≤ k) →
      (∀ s, 0 ≤ s → ‖trainingResidual f Xs y (θ_traj s)‖ ≤
        ‖trainingResidual f Xs y θ₀‖ * Real.exp (-ν * s)) →
      ∀ t, 0 ≤ t → |⟪tangentFeature f xs θ₀, θ_traj t - θ₀⟫ +
        (L⁻¹ *ᵥ fun α => L' (Fin.last m) (Fin.castSucc α)) ⬝ᵥ
          ((trainingResidual f Xs y θ₀).ofLp -
            NormedSpace.exp (-(t / (m : ℝ)) • L) *ᵥ (trainingResidual f Xs y θ₀).ofLp)| ≤
        A * (j + k + e) + ε := by
  set G := Real.sqrt (|L' (Fin.last m) (Fin.last m)| + 1)
  set b := ‖(WithLp.toLp 2 fun α => L' (Fin.last m) (Fin.castSucc α) : EuclideanSpace ℝ (Fin m))‖
  obtain ⟨S, hS, hSε⟩ :=
    exists_nonneg_mul_exp_neg_le ((m : ℝ)⁻¹ * R * (G * 1 + 1 + 2 * b) / ν) hν hε
  refine ⟨S * ((m : ℝ)⁻¹ * (G * R)) + S * ((m : ℝ)⁻¹ * R) +
    S * ((m : ℝ)⁻¹ * (b * ((m : ℝ)⁻¹ * R * S))), by positivity,
    fun {P} f Xs xs y {θ₀ θ_traj j k e} hflow hdiff hr hj1 he1 he hJ hK hdecay t ht => ?_⟩
  obtain ⟨hk, hg⟩ := norm_crossKernel_sub_le_and_norm_tangentFeature_le f Xs xs hm θ₀ L' he1 he
  have hK' : ∀ s ∈ Set.Icc 0 S, ‖empiricalNTKMatrix f Xs (θ_traj s) - L‖ ≤ k + e := fun s hs =>
    (norm_sub_le_norm_sub_add_norm_sub _ (empiricalNTKMatrix f Xs θ₀) _).trans
      (add_le_add (hK s hs.1)
        (hL ▸ (norm_empiricalNTKMatrix_sub_submatrix_le f Xs xs θ₀ L').trans he))
  have hj0 := (norm_nonneg _).trans (hJ 0 le_rfl)
  have he0 := (norm_nonneg _).trans he
  refine (abs_inner_displacement_add_frozenPrediction_le_of_exp_decay f Xs y (Nat.cast_pos.2 hm)
    hflow hdiff _ hS L hLpsd hlam _ _ (mulVec_inv_mulVec hLinv _) hν hνlam hJ hK' hk hdecay t
    ht).trans (add_le_add (frozenPrediction_error_le hS le_rfl (by positivity) (Real.sqrt_nonneg _)
      (norm_nonneg _) hg (norm_nonneg _) hr (norm_nonneg _) hj0
      ((norm_nonneg _).trans (hK 0 le_rfl)) he0) (le_trans ?_ hSε))
  gcongr

/-- **From the frozen prediction to the network.** The network output at a test input `xs` is its
linearization at the initialization up to the Taylor error, which is controlled by the bound `R₀` on
the readout weights and the displacement `C`. So if the linearized change plus `q` is at most `B` in
absolute value, the change of the network output plus `q` is at most `B` plus the Taylor error. -/
private lemma abs_netFromParams_sub_add_le {φ : ℝ → ℝ} {C₁ C₂ : ℝ} (hact : SmoothActivation φ C₁ C₂)
    {n d : ℕ} (hn : 0 < n) (xs : Fin d → ℝ) {p : (Fin n → Fin d → ℝ) × (Fin n → ℝ)}
    {θ : EuclideanSpace ℝ (Fin (n * d + n))} {R₀ C B q : ℝ} (hR : ∀ i, |p.2 i| ≤ R₀)
    (hΔ : ‖θ - packParams p.1 p.2‖ ≤ C)
    (hB : |⟪tangentFeature (netFromParams φ n d) xs (packParams p.1 p.2),
      θ - packParams p.1 p.2⟫ + q| ≤ B) :
    |netFromParams φ n d xs θ - netFromParams φ n d xs (packParams p.1 p.2) + q| ≤
      (Real.sqrt (2 * R₀ ^ 2 * C₂ ^ 2 * (∑ j : Fin d, xs j ^ 2) ^ 2 +
        3 * C₁ ^ 2 * (∑ j : Fin d, xs j ^ 2)) / Real.sqrt (n : ℝ)) / 2 * C ^ 2 + B := by
  have htay := abs_netFromParams_sub_linearization_le_of_disp hact hn xs
    (fun i => by simpa only [packParams_apply_idxA] using hR i) hΔ
  rw [← tangentFeature_netFromParams_of_differentiable φ hact.differentiable] at htay
  refine (le_of_eq (congrArg abs ?_)).trans ((abs_add_le _ _).trans (add_le_add htay hB))
  ring

/-- **Fixed-time test prediction (finite horizon, no spectral gap).** Let `θ n p` be trajectories
solving the gradient-flow ODE for almost every initialization, let `K_∞ = limitingFullNTKMatrix φ X`
be invertible and `k_∞(x, X)_α` the train-test entry of the limiting NTK of the extended dataset
`(X, x)`. Then for every fixed `t ≥ 0`, test input `x` and `ε₀ > 0`, the probability that the
trained network output at `x` deviates from the kernel-regression prediction
`f₀(x) - a ⬝ᵥ (r₀ - exp(-(t / m) K_∞) r₀)`, `a = K_∞⁻¹ k_∞(x, X)`, `r₀ = f₀(X) - y`, by more than
`ε₀` tends to zero. Equivalently `f_t(x) ≈ f₀(x) + k_∞(x, X)ᵀ K_∞⁻¹ (I - exp(-(t / m) K_∞))
(y - f₀(X))`, the closed-form predictor of the source, where `f₀` is the (random) initial network.
The proof combines the Taylor bound at the test input, the Jacobian and kernel drift of the
finite-horizon lazy-training event, initialization concentration of the extended NTK Gram matrix
(whose last row is the train-test cross-kernel, so no separate cross-kernel concentration is
needed),
and the deterministic `abs_inner_displacement_add_frozenPrediction_le`. -/
theorem tendsto_measure_test_prediction_finite_horizon
    {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (φ : ℝ → ℝ) {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂)
    (X : Fin m → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin m))
    (hKinv : IsUnit (limitingFullNTKMatrix φ X)) (t : ℝ) (ht : 0 ≤ t) (x : Fin d → ℝ)
    (θ : ∀ n : ℕ, (Fin n → Fin d → ℝ) × (Fin n → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin (n * d + n)))
    (hθ_flow : ∀ n, ∀ᵐ p ∂((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d =>
        gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)),
      ForwardGFTrajectory (mseLoss (netFromParams φ n d)
        (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y) (packParams p.1 p.2) (θ n p))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Filter.Tendsto
      (fun n => ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n => gaussianReal 0 1)) {p | ε₀ <
        |netFromParams φ n d (fun j => (Real.sqrt (d : ℝ))⁻¹ * x j) (θ n p t) -
          netFromParams φ n d (fun j => (Real.sqrt (d : ℝ))⁻¹ * x j) (θ n p 0) +
          ((limitingFullNTKMatrix φ X)⁻¹ *ᵥ (fun α : Fin m =>
            limitingFullNTKMatrix φ (Fin.snoc (α := fun _ => Fin d → ℝ) X x : Fin (m + 1) →
              Fin d → ℝ) (Fin.last m) (Fin.castSucc α))) ⬝ᵥ
            ((trainingResidual (netFromParams φ n d)
                (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (θ n p 0)).ofLp -
              NormedSpace.exp (-(t / (m : ℝ)) • limitingFullNTKMatrix φ X) *ᵥ
                (trainingResidual (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (θ n p 0)).ofLp)|})
      Filter.atTop (nhds 0) := by
  set Xs : Fin m → Fin d → ℝ := fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j
  set xs : Fin d → ℝ := fun j => (Real.sqrt (d : ℝ))⁻¹ * x j
  have hφ := hact.differentiable
  obtain ⟨hL2, -, hdL2, -⟩ := activation_memLp_two hact (d := d)
  refine tendsto_measure_of_eventually_good_events hθ_flow fun c hc => ?_
  obtain ⟨R, C, _, freezeRate, jacRate, _, N, hR, hfr, hjr, -, h⟩ :=
    exists_measurableSet_finite_horizon_lazy_training_event hm φ hact X y t ht
      (δ := min 1 (c / 8)) (ε := c / 4) (lt_min one_pos (by positivity)) (min_le_left _ _)
      (by positivity)
  obtain ⟨A, hA, hAb⟩ := exists_frozenPrediction_window_bound (ι := Fin d → ℝ) hm _
    (limitingFullNTKMatrix_snoc_castSucc φ X x) (limitingFullNTKMatrix_posSemidef φ X
      hφ.continuous.measurable (fun α => hL2 (Xs α)) (fun α => hdL2 (Xs α))) hKinv ht hR
  obtain ⟨e, he, he1, heA⟩ := exists_pos_le_one_mul_le hA (half_pos hε₀)
  have hb := (tendsto_testLinearizationRate xs C₁ C₂ C
    (lt_min one_pos (by positivity) : 0 < min 1 (c / 8))).add ((hjr.add hfr).const_mul A)
  rw [add_zero, mul_zero, add_zero] at hb
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_gt_atTop 0,
    hb.eventually (gt_mem_nhds (half_pos hε₀)),
    eventually_measureReal_compl_extendedKernel_le hd hact X x he (half_pos hc)]
    with n hn hn0 hbn hU
  obtain ⟨E, hEm, hE, hEp⟩ := h n hn
  refine ⟨_, (measureReal_compl_inter_le _ E _).trans (add_le_add ?_ hU |>.trans_eq
    (add_halves c)), ?_⟩
  · rw [probReal_compl_eq_one_sub hEm]
    linarith [min_le_right 1 (c / 8)]
  rintro p ⟨hpE, hpU⟩ hflow hbad
  obtain ⟨hres, hp2, -, hall⟩ := hEp p hpE
  have hall := hall (θ n p) hflow
  have herr := abs_netFromParams_sub_add_le hact hn0 xs hp2 (hall t ⟨ht, le_rfl⟩).2.2.2
    (hAb _ Xs xs y hflow (fun u β => (hasFDerivAt_netFromParams φ n d (Xs β) _
      fun _ => hφ.differentiableAt).differentiableAt) hres he1 hpU (fun s hs => (hall s hs).2.1)
      (fun s hs => (hall s hs).1) t ⟨ht, le_rfl⟩)
  rw [hflow.init] at hbad
  linarith

/-- **Test prediction uniformly in time under a positive limiting gap.** Let `K_∞ =
limitingFullNTKMatrix φ X` be positive definite (for instance under feature independence,
`limitingFullNTKMatrix_posDef_of_ae_independent`) and `θ n p` gradient-flow trajectories for almost
every initialization. For every test input `x` and `ε₀ > 0` the probability that, at *some* time
`t ≥ 0`, the trained output at `x` deviates from `f₀(x) - a ⬝ᵥ (r₀ - exp(-(t / m) K_∞) r₀)`,
`a = K_∞⁻¹ k_∞(x, X)`, by more than `ε₀` tends to zero. This is
`tendsto_measure_test_prediction_finite_horizon` with the horizon removed: the positive gap makes
the residual, the frozen residual and hence the error curve's derivative decay exponentially, which
controls the tail beyond a window
(`abs_inner_displacement_add_frozenPrediction_le_of_exp_decay`). -/
theorem tendsto_measure_test_prediction_global_positive_gap
    {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (φ : ℝ → ℝ) {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂)
    (X : Fin m → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin m))
    (hKpd : (limitingFullNTKMatrix φ X).PosDef) (x : Fin d → ℝ)
    (θ : ∀ n : ℕ, (Fin n → Fin d → ℝ) × (Fin n → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin (n * d + n)))
    (hθ_flow : ∀ n, ∀ᵐ p ∂((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d =>
        gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)),
      ForwardGFTrajectory (mseLoss (netFromParams φ n d)
        (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y) (packParams p.1 p.2) (θ n p))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Filter.Tendsto
      (fun n => ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n => gaussianReal 0 1)) {p | ∃ t ∈ Set.Ici (0 : ℝ), ε₀ <
        |netFromParams φ n d (fun j => (Real.sqrt (d : ℝ))⁻¹ * x j) (θ n p t) -
          netFromParams φ n d (fun j => (Real.sqrt (d : ℝ))⁻¹ * x j) (θ n p 0) +
          ((limitingFullNTKMatrix φ X)⁻¹ *ᵥ (fun α : Fin m =>
            limitingFullNTKMatrix φ (Fin.snoc (α := fun _ => Fin d → ℝ) X x : Fin (m + 1) →
              Fin d → ℝ) (Fin.last m) (Fin.castSucc α))) ⬝ᵥ
            ((trainingResidual (netFromParams φ n d)
                (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (θ n p 0)).ofLp -
              NormedSpace.exp (-(t / (m : ℝ)) • limitingFullNTKMatrix φ X) *ᵥ
                (trainingResidual (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (θ n p 0)).ofLp)|})
      Filter.atTop (nhds 0) := by
  set Xs : Fin m → Fin d → ℝ := fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j
  set xs : Fin d → ℝ := fun j => (Real.sqrt (d : ℝ))⁻¹ * x j
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hφ := hact.differentiable
  obtain ⟨lam, hlam, hgapK⟩ := exists_pos_sub_smul_one_posSemidef_of_posDef hKpd
  refine tendsto_measure_of_eventually_good_events hθ_flow fun c hc => ?_
  -- the global lazy-training event with a positive gap
  obtain ⟨freezeRate, jacRate, _, N, C, M, R, hfr, hjr, -, -, -, -, hR, h⟩ :=
    exists_measurableSet_global_lazy_training_event_with_extra hm hd φ hact X y lam hlam hgapK
      (δ := min 1 (c / 8)) (ε := c / 8) (lt_min one_pos (by positivity)) (min_le_left _ _)
      (by positivity) (fun _ => Set.univ) (fun _ _ => MeasurableSet.univ) (κ := 0)
      (fun n _ => by simp)
  have hε₄ : 0 < ε₀ / 4 := by positivity
  obtain ⟨A, hA, hAb⟩ := exists_frozenPrediction_global_bound (ι := Fin d → ℝ) hm _
    (limitingFullNTKMatrix_snoc_castSucc φ X x) hKpd.posSemidef hKpd.isUnit
    (rayleigh_lower_bound_of_sub_smul_posSemidef _ lam hgapK) (ν := lam / (4 * m)) (by positivity)
    (div_le_div_of_nonneg_left hlam.le hm' (by linarith)) hR hε₄
  obtain ⟨e, he, he1, heA⟩ := exists_pos_le_one_mul_le hA hε₄
  have hb := (tendsto_testLinearizationRate xs C₁ C₂ C
    (lt_min one_pos (by positivity) : 0 < min 1 (c / 8))).add ((hjr.add hfr).const_mul A)
  rw [add_zero, mul_zero, add_zero] at hb
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_gt_atTop 0,
    hb.eventually (gt_mem_nhds (half_pos hε₀)), hjr.eventually (gt_mem_nhds one_pos),
    eventually_measureReal_compl_extendedKernel_le hd hact X x he (half_pos hc)]
    with n hn hn0 hbn hj1 hU
  obtain ⟨E, hEm, hE, hEp⟩ := h n hn
  refine ⟨_, (measureReal_compl_inter_le _ E _).trans (add_le_add ?_ hU |>.trans_eq
    (add_halves c)), ?_⟩
  · rw [probReal_compl_eq_one_sub hEm]
    linarith [min_le_right 1 (c / 8)]
  rintro p ⟨hpE, hpU⟩ hflow ⟨t, ht, hbad⟩
  obtain ⟨-, -, hall, hp2⟩ := hEp p hpE
  obtain ⟨⟨horig, -⟩, hcert⟩ := hall (θ n p) hflow
  have hres := (hcert 0 le_rfl).2.2.1
  rw [mul_zero, Real.exp_zero, mul_one, hflow.init] at hres
  have herr := abs_netFromParams_sub_add_le hact hn0 xs hp2 (hcert t ht).1
    (hAb _ Xs xs y hflow (fun u β => (hasFDerivAt_netFromParams φ n d (Xs β) _
      fun _ => hφ.differentiableAt).differentiableAt) hres hj1.le he1 hpU
      (fun s hs => (hcert s hs).2.2.2.1) (fun s hs => (horig s hs).2.1)
      (fun s hs => (horig s hs).2.2.1) t ht)
  rw [hflow.init] at hbad
  linarith

/-- **Forgetting the frozen residual.** If `L` has Rayleigh quotient at least `lam > 0`, then at
times `t ≥ T₀` the term `a ⬝ᵥ exp(-(t / m) L) r₀` is at most `‖a‖ R exp(-(lam / m) T₀)`, so it can
be dropped at the price of that error. -/
private lemma abs_add_dotProduct_le_of_late_time {m : ℕ} (hm : 0 < m) {L : Matrix (Fin m) (Fin m) ℝ}
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : ∀ v : EuclideanSpace ℝ (Fin m), lam * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (L *ᵥ v.ofLp))
    (a : Fin m → ℝ) {r₀ : EuclideanSpace ℝ (Fin m)} {q ε ε' R T₀ t : ℝ} (hT₀ : 0 ≤ T₀) (ht : T₀ ≤ t)
    (hr₀ : ‖r₀‖ ≤ R)
    (h : |q + a ⬝ᵥ (r₀.ofLp - NormedSpace.exp (-(t / (m : ℝ)) • L) *ᵥ r₀.ofLp)| ≤ ε)
    (hT : ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin m))‖ * R * Real.exp (-(lam / m) * T₀) ≤ ε') :
    |q + a ⬝ᵥ r₀.ofLp| ≤ ε + ε' := by
  set ρ : Fin m → ℝ := NormedSpace.exp (-(t / (m : ℝ)) • L) *ᵥ r₀.ofLp
  have hρ : ‖(WithLp.toLp 2 ρ : EuclideanSpace ℝ (Fin m))‖ ≤ R * Real.exp (-(lam / m) * T₀) := by
    refine (matrix_exp_residual_decay L r₀ lam hlam (Nat.cast_pos.2 hm) t (hT₀.trans ht)).trans ?_
    have := (norm_nonneg _).trans hr₀
    have hexp : -(lam / (m : ℝ)) * t ≤ -(lam / m) * T₀ :=
      mul_le_mul_of_nonpos_left ht (neg_nonpos.2 (by positivity))
    gcongr
  have hdot : |a ⬝ᵥ ρ| ≤ ε' := by
    refine (abs_dotProduct_le_norm_mul_norm _ _).trans (le_trans ?_ hT)
    rw [mul_assoc]
    gcongr
  calc |q + a ⬝ᵥ r₀.ofLp| = |(q + a ⬝ᵥ (r₀.ofLp - ρ)) + a ⬝ᵥ ρ| := by rw [dotProduct_sub]; ring_nf
    _ ≤ ε + ε' := (abs_add_le _ _).trans (add_le_add h hdot)

/-- **Kernel interpolation at a test point (ridgeless kernel regression).** Under the hypotheses of
`tendsto_measure_test_prediction_global_positive_gap`, the trained network converges, first as the
width grows and then as time grows, to the ridgeless kernel-regression interpolant: for every
`ε₀, c > 0` there is a time `T₀` such that for all large `n`, with probability at least `1 - c`,
`|f_t(x) - (f₀(x) + k_∞(x, X)ᵀ K_∞⁻¹ (y - f₀(X)))| ≤ ε₀` simultaneously for all `t ≥ T₀`. Here
`a ⬝ᵥ r₀ = -k_∞ᵀ K_∞⁻¹ (y - f₀(X))` with `a = K_∞⁻¹ k_∞` and `r₀ = f₀(X) - y`. (This is
zero-ridge regression, i.e. minimum-norm interpolation, not positive-ridge kernel ridge regression;
for the frozen empirical features it is the minimum-norm solution of `affine_minNorm_pythagoras`.)
The time `T₀` depends on `ε₀`, `c` and the tightness radius of the initial residual, not on `n`. -/
theorem test_prediction_kernel_interpolation_limit
    {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (φ : ℝ → ℝ) {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂)
    (X : Fin m → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin m))
    (hKpd : (limitingFullNTKMatrix φ X).PosDef) (x : Fin d → ℝ)
    (θ : ∀ n : ℕ, (Fin n → Fin d → ℝ) × (Fin n → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin (n * d + n)))
    (hθ_flow : ∀ n, ∀ᵐ p ∂((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d =>
        gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)),
      ForwardGFTrajectory (mseLoss (netFromParams φ n d)
        (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y) (packParams p.1 p.2) (θ n p))
    {ε₀ c : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) :
    ∃ T₀ : ℝ, ∀ᶠ n in Filter.atTop, ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d =>
        gaussianReal 0 1).prod (Measure.pi fun _ : Fin n =>
            gaussianReal 0 1)) {p | ∃ t ∈ Set.Ici T₀, ε₀ <
        |netFromParams φ n d (fun j => (Real.sqrt (d : ℝ))⁻¹ * x j) (θ n p t) -
          netFromParams φ n d (fun j => (Real.sqrt (d : ℝ))⁻¹ * x j) (θ n p 0) +
          ((limitingFullNTKMatrix φ X)⁻¹ *ᵥ (fun α : Fin m =>
            limitingFullNTKMatrix φ (Fin.snoc (α := fun _ => Fin d → ℝ) X x : Fin (m + 1) →
              Fin d → ℝ) (Fin.last m) (Fin.castSucc α))) ⬝ᵥ
            (trainingResidual (netFromParams φ n d)
              (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (θ n p 0)).ofLp|} ≤
      ENNReal.ofReal c := by
  obtain ⟨lam, hlam, hgapK⟩ := exists_pos_sub_smul_one_posSemidef_of_posDef hKpd
  have hrr := rayleigh_lower_bound_of_sub_smul_posSemidef _ lam hgapK
  -- tightness of the initial residual
  obtain ⟨R, -, hR⟩ := exists_initial_residual_radius φ X y
    hact.differentiable.continuous.measurable (fun α => (activation_memLp_two hact).1 _)
    (ENNReal.ofReal_pos.2 (half_pos hc))
  -- a time after which the frozen residual is negligible
  obtain ⟨T₀, hT₀, hT⟩ := exists_nonneg_mul_exp_neg_le
    (‖(WithLp.toLp 2 ((limitingFullNTKMatrix φ X)⁻¹ *ᵥ (fun α : Fin m =>
      limitingFullNTKMatrix φ (Fin.snoc (α := fun _ => Fin d → ℝ) X x : Fin (m + 1) → Fin d → ℝ)
        (Fin.last m) (Fin.castSucc α))) : EuclideanSpace ℝ (Fin m))‖ * R)
    (div_pos hlam (Nat.cast_pos.2 hm)) (half_pos hε₀)
  refine ⟨T₀, ?_⟩
  filter_upwards [(tendsto_measure_test_prediction_global_positive_gap hm hd φ hact X y hKpd x θ
    hθ_flow (half_pos hε₀)).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hc)))] with n hn
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans
    ((add_le_add hn.le (hR n)).trans_eq ?_))
  · filter_upwards [hθ_flow n] with p hflow hp
    obtain ⟨t, ht, hgt⟩ := hp
    by_contra hcon
    obtain ⟨h1, h2⟩ := not_or.1 hcon
    have h1 := not_lt.1 fun h => h1 ⟨t, hT₀.trans ht, h⟩
    rw [hflow.init] at h1 hgt
    exact hgt.not_ge ((abs_add_dotProduct_le_of_late_time hm hlam hrr _ hT₀ ht (not_lt.1 h2) h1
      hT).trans_eq (add_halves ε₀))
  · rw [← ENNReal.ofReal_add (half_pos hc).le (half_pos hc).le, add_halves]

/-- The residual `θ ↦ r(θ)` of a differentiable-activation two-layer network is continuous in the
packed parameters. -/
lemma continuous_trainingResidual_netFromParams {m : ℕ} (φ : ℝ → ℝ)
    (hφ : Differentiable ℝ φ) (n d : ℕ) (X : Fin m → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin (n * d + n)) =>
      trainingResidual (netFromParams φ n d) X y θ) := by
  have hnet : ∀ x : Fin d → ℝ, Continuous (fun θ : EuclideanSpace ℝ (Fin (n * d + n)) =>
      netFromParams φ n d x θ) := fun x =>
    continuous_iff_continuousAt.2 fun θ =>
      (hasFDerivAt_netFromParams φ n d x θ fun i => hφ.differentiableAt).continuousAt
  exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun α => hnet (X α))).sub
    continuous_const

/-- **Fixed-time residual limit (no spectral gap).** Let `θ n p` be trajectories that are
measurable in the initialization and solve the gradient-flow ODE almost everywhere. Then for every
fixed `t ≥ 0` the trained residual on the paper's scaled dataset converges in distribution to the
frozen-kernel prediction `exp(-(t / m) K_∞) (G - y)` with `G ~ 𝒩(0, Φ^{(∞)})`. This is the residual
half of the finite-horizon target: the initial residual weak limit is pushed through the matrix
exponential and compared with the actual residual by
`tendsto_measure_residual_sub_matrix_exp_finite_horizon`. -/
theorem tendstoInDistribution_trainingResidual_matrix_exp
    {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (φ : ℝ → ℝ) {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂)
    (X : Fin m → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) (ht : 0 ≤ t)
    (θ : ∀ n : ℕ, (Fin n → Fin d → ℝ) × (Fin n → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin (n * d + n)))
    (hθ_meas : ∀ n t, AEMeasurable (fun p => θ n p t) ((Measure.pi fun _ : Fin n => Measure.pi fun _
        : Fin d => gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)))
    (hθ_flow : ∀ n, ∀ᵐ p ∂((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d =>
        gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)),
      ForwardGFTrajectory (mseLoss (netFromParams φ n d)
        (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y) (packParams p.1 p.2) (θ n p)) :
    TendstoInDistribution
      (fun n (p : (Fin n → Fin d → ℝ) × (Fin n → ℝ)) =>
        trainingResidual (netFromParams φ n d)
          (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (θ n p t))
      Filter.atTop
      (fun G : EuclideanSpace ℝ (Fin m) =>
        (WithLp.toLp 2 ((NormedSpace.exp (-(t / (m : ℝ)) • limitingFullNTKMatrix φ X)) *ᵥ
          (G - y).ofLp) : EuclideanSpace ℝ (Fin m)))
      (fun n => ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n => gaussianReal 0 1)))
      (multivariateGaussian 0
        (limitingCovariance φ (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j))) := by
  have hφ := hact.differentiable
  have hmeasφ : Measurable φ := hφ.continuous.measurable
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin m) =>
      (WithLp.toLp 2 ((NormedSpace.exp (-(t / (m : ℝ)) • limitingFullNTKMatrix φ X)) *ᵥ
        v.ofLp) : EuclideanSpace ℝ (Fin m))) :=
    (Matrix.toEuclideanLin (NormedSpace.exp (-(t / (m : ℝ)) • limitingFullNTKMatrix φ X))
      ).continuous_of_finiteDimensional
  have hX := tendstoInDistribution_initial_trainingResidual φ X y hmeasφ fun α =>
    (activation_memLp_two hact (d := d)).1 _
  exact tendstoInDistribution_of_tendsto_measure_norm_sub _ _ _
    (hX.continuous_comp (g := fun v : EuclideanSpace ℝ (Fin m) =>
      (WithLp.toLp 2 ((NormedSpace.exp (-(t / (m : ℝ)) • limitingFullNTKMatrix φ X)) *ᵥ
        v.ofLp) : EuclideanSpace ℝ (Fin m))) hcont)
    (fun ε₀ hε₀ => tendsto_measure_residual_sub_matrix_exp_finite_horizon hm hd φ hact X y t ht θ
      hθ_flow hε₀)
    fun n => (continuous_trainingResidual_netFromParams φ hφ n d _ y).measurable.comp_aemeasurable
      (hθ_meas n t)

/-- **Fixed-time prediction limit (no spectral gap).** The network predictions on the scaled
dataset converge in distribution to `y + exp(-(t / m) K_∞) (G - y)`; see
`tendstoInDistribution_trainingResidual_matrix_exp`. -/
theorem tendstoInDistribution_trainingOutputs_matrix_exp
    {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (φ : ℝ → ℝ) {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂)
    (X : Fin m → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) (ht : 0 ≤ t)
    (θ : ∀ n : ℕ, (Fin n → Fin d → ℝ) × (Fin n → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin (n * d + n)))
    (hθ_meas : ∀ n t, AEMeasurable (fun p => θ n p t) ((Measure.pi fun _ : Fin n => Measure.pi fun _
        : Fin d => gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)))
    (hθ_flow : ∀ n, ∀ᵐ p ∂((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d =>
        gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)),
      ForwardGFTrajectory (mseLoss (netFromParams φ n d)
        (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y) (packParams p.1 p.2) (θ n p)) :
    TendstoInDistribution
      (fun n (p : (Fin n → Fin d → ℝ) × (Fin n → ℝ)) =>
        WithLp.toLp 2 (fun α => netFromParams φ n d
          (fun j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ n p t)))
      Filter.atTop
      (fun G : EuclideanSpace ℝ (Fin m) =>
        y + (WithLp.toLp 2 ((NormedSpace.exp (-(t / (m : ℝ)) • limitingFullNTKMatrix φ X)) *ᵥ
          (G - y).ofLp) : EuclideanSpace ℝ (Fin m)))
      (fun n => ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n => gaussianReal 0 1)))
      (multivariateGaussian 0
        (limitingCovariance φ (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j))) := by
  have h := (tendstoInDistribution_trainingResidual_matrix_exp hm hd φ hact X y t ht θ hθ_meas
    hθ_flow).continuous_comp (g := fun v : EuclideanSpace ℝ (Fin m) => y + v) (by fun_prop)
  convert h using 3 with n p <;> first | rfl | simp [trainingResidual]

end

end NTK
