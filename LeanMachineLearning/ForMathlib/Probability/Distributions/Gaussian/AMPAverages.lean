/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianStein
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.InnerPowMoments
public import LeanMachineLearning.ForMathlib.Probability.UniformStrongLaw
public import Mathlib.Analysis.PSeries
public import Mathlib.Probability.Independence.InfinitePi
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianGram

/-!
# Averages of a signal and independent Gaussian noises

Facts about `μ ⊗ γ^K`, a side information `s : S` together with `K` independent standard Gaussians:
functions of a linear form of the noises reduce to one Gaussian, and their empirical averages over
i.i.d. samples converge uniformly in the coefficients. The signal entry is a function `σ s` of the
side information.

## Main results

* `ProbabilityTheory.integral_prod_pi_gaussianReal_mul_comp_sum_mul`: integration by parts.
* `ProbabilityTheory.ae_tendsto_average_comp_sum_mul`: the uniform law of large numbers.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace Finset Filter Topology
open scoped RealInnerProductSpace NNReal Matrix

namespace ProbabilityTheory

/-! ### Averages over the signal and the Gaussian noises -/

section Average

variable {K : ℕ} {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
  {σ : S → ℝ}

local notation "γK" => Measure.pi fun _ : Fin K => gaussianReal 0 1

/-- A coordinate of the noise is square integrable. -/
theorem memLp_snd_apply_prod_pi_gaussianReal (j : Fin K) :
    MemLp (fun x : S × (Fin K → ℝ) => x.2 j) 2 (μ.prod γK) :=
  (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
    ((measurePreserving_eval (fun _ : Fin K => gaussianReal 0 1) j).comp measurePreserving_snd)

omit [IsProbabilityMeasure μ] in
/-- A linear form of independent standard Gaussians is a multiple of one standard Gaussian,
jointly with the signal. -/
theorem map_prod_pi_gaussianReal_sum_mul (r : Fin K → ℝ) :
    (μ.prod γK).map (fun x => (x.1, ∑ j, r j * x.2 j)) =
      (μ.prod (gaussianReal 0 1)).map fun p => (p.1, √(∑ j, r j ^ 2) * p.2) := by
  have h : Measure.map (fun g => ∑ j, r j * g j) γK =
      (gaussianReal 0 1).map fun z => √(∑ j, r j ^ 2) * z := by
    have h1 := map_inner_stdGaussian_eq_map_mul (WithLp.toLp 2 r : EuclideanSpace ℝ (Fin K))
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
      EuclideanSpace.norm_eq] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    refine Eq.trans (Measure.map_congr (ae_of_all _ fun g => ?_)) h1
    simp [PiLp.inner_apply, mul_comm]
  have h2 : (μ.prod γK).map (fun x => (x.1, ∑ j, r j * x.2 j)) =
      (μ.map id).prod (Measure.map (fun g => ∑ j, r j * g j) γK) :=
    (Measure.map_prod_map μ γK measurable_id
      (show Measurable fun g : Fin K → ℝ => ∑ j, r j * g j by fun_prop)).symm
  have h3 : (μ.prod (gaussianReal 0 1)).map (fun p => (p.1, √(∑ j, r j ^ 2) * p.2)) =
      (μ.map id).prod ((gaussianReal 0 1).map fun z => √(∑ j, r j ^ 2) * z) :=
    (Measure.map_prod_map μ (gaussianReal 0 1) measurable_id
      (measurable_const_mul (√(∑ j, r j ^ 2)))).symm
  rw [h2, h3, h]

omit [IsProbabilityMeasure μ] in
/-- Averages of a function of the signal and of a linear form of the noises only depend on the
norm of the coefficients. -/
theorem integral_prod_pi_gaussianReal_comp_sum_mul (r : Fin K → ℝ) {F : S × ℝ → ℝ} (hF :
    Measurable F) :
    ∫ x, F (x.1, ∑ j, r j * x.2 j) ∂μ.prod γK =
      ∫ p, F (p.1, √(∑ j, r j ^ 2) * p.2) ∂μ.prod (gaussianReal 0 1) := by
  rw [← integral_map (φ := fun x : S × (Fin K → ℝ) => (x.1, ∑ j, r j * x.2 j))
      (f := F) (by fun_prop) hF.aestronglyMeasurable, map_prod_pi_gaussianReal_sum_mul,
    integral_map (by fun_prop) hF.aestronglyMeasurable]

/-- **Gaussian integration by parts** along one coordinate, for a function of an affine image of a
standard Gaussian vector. -/
theorem integral_pi_gaussianReal_mul_comp_add_sum_mul {κ ι : Type*} [Fintype κ] [Fintype ι]
    (θ : κ → ι → ℝ) (j : ι)
    {Ψ : (κ → ℝ) → ℝ} {Ψ' : (κ → ℝ) → κ → ℝ}
    (c : κ → ℝ) {C D : ℝ}
    (hΨ : ∀ t, HasFDerivAt Ψ
      (∑ a, Ψ' t a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) a) t)
    (hC : ∀ t, |Ψ t| ≤ C) (hD : ∀ t a, |Ψ' t a| ≤ D) :
    ∫ g, g j * Ψ (fun a => c a + ∑ i, θ a i * g i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∑ a, θ a j * ∫ g, Ψ' (fun a => c a + ∑ i, θ a i * g i) a
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  classical
  set A : Matrix (Option κ) ι ℝ :=
    Matrix.of fun o i => o.elim (if i = j then 1 else 0) fun a => θ a i with hA
  set T := ContinuousLinearMap.pi fun a : κ =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option κ => ℝ) (some a) with hT
  set F := fun y : Option κ → ℝ => Ψ (c + T y) with hF
  have hAT (g : ι → ℝ) : c + T (A *ᵥ g) =
      fun a => c a + ∑ i, θ a i * g i := rfl
  have hAj (g : ι → ℝ) : (A *ᵥ g) none = g j := by
    simp [hA, Matrix.mulVec, dotProduct]
  have hFd (y) : HasFDerivAt F ((∑ a, Ψ' (c + T y) a •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) a).comp T) y :=
    (hΨ _).comp y (T.hasFDerivAt.const_add _)
  have hpart (y) (l : Option κ) : (fderiv ℝ F y) (Pi.single l 1) =
      ∑ a, Ψ' (c + T y) a * (Pi.single l 1 : Option κ → ℝ) (some a) := by
    rw [(hFd y).fderiv]
    simp [hT]
  have h := integral_mulVec_mul_comp_mulVec_eq_sum_of_exp_l1_growth A none (F := F)
    (fun y => (hFd y).differentiableAt) (C := C) (c := 0)
    (fun y => by simpa using (hC _))
    (D := fun _ => ∑ _a : κ, D) (d := 0) (fun l y => by
      rw [hpart, Pi.zero_apply, zero_mul, Real.exp_zero, mul_one]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hD _ a)
      rw [Pi.single_apply]
      split_ifs <;> simp)
  simp only [hF, hAT, hAj] at h
  rw [h, Fintype.sum_option]
  have h0 (g : ι → ℝ) : (fderiv ℝ F (A *ᵥ g)) (Pi.single none 1) = 0 := by
    rw [hpart]
    simp
  have h1 (b : κ) (g : ι → ℝ) : (fderiv ℝ F (A *ᵥ g)) (Pi.single (some b) 1) =
      Ψ' (fun a => c a + ∑ i, θ a i * g i) b := by
    rw [hpart, hAT]
    simp [Pi.single_apply]
  have h2 (b : κ) : (A * A.transpose) none (some b) = θ b j := by
    simp [hA, Matrix.mul_apply]
    rfl
  have h3 : (∫ g, (fderiv ℝ F (A *ᵥ g)) (Pi.single none 1)
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) = 0 := by
    simp only [h0, integral_zero]
  have h4 (b : κ) : (∫ g, (fderiv ℝ F (A *ᵥ g)) (Pi.single (some b) 1)
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) =
      ∫ g, Ψ' (fun a => c a + ∑ i, θ a i * g i) b ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
    simp only [h1]
  refine (congrArg₂ (· + ·) (congrArg (_ * ·) h3)
    (sum_congr rfl fun b _ => congrArg₂ (· * ·) (h2 b) (h4 b))).trans ?_
  simp only [mul_zero, zero_add]

/-- Gaussian integration by parts in one of the noises, for a function of several linear forms of
the noises: the derivative in each form is weighted by the coefficient of that noise in it. -/
theorem integral_prod_pi_gaussianReal_mul_comp_sum_mul {k : ℕ} [SFinite μ]
    (θ : Fin k → Fin K → ℝ) (j : Fin K) {Ψ : (Fin k → ℝ) × S → ℝ}
    {Ψ' : (Fin k → ℝ) × S → Fin k → ℝ} (hΨm : Measurable Ψ) (hΨ'm : Measurable Ψ')
    (hσ : Measurable σ) (c : Fin k → ℝ) {C D : ℝ}
    (hΨ : ∀ t v, HasFDerivAt (fun t => Ψ (t, v))
      (∑ a, Ψ' (t, v) a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a) t)
    (hC : ∀ p, |Ψ p| ≤ C) (hD : ∀ p a, |Ψ' p a| ≤ D) :
    ∫ x, x.2 j * Ψ (fun a => c a * σ x.1 + ∑ i, θ a i * x.2 i, x.1) ∂μ.prod γK =
      ∑ a, θ a j * ∫ x, Ψ' (fun a => c a * σ x.1 + ∑ i, θ a i * x.2 i, x.1) a ∂μ.prod γK := by
  have harg : Measurable fun x : S × (Fin K → ℝ) =>
      (fun a => c a * σ x.1 + ∑ i, θ a i * x.2 i, x.1) := by fun_prop
  have hint : Integrable (fun x : S × (Fin K → ℝ) =>
      x.2 j * Ψ (fun a => c a * σ x.1 + ∑ i, θ a i * x.2 i, x.1)) (μ.prod γK) :=
    ((memLp_snd_apply_prod_pi_gaussianReal j).integrable one_le_two).mul_bdd (c := C)
      (hΨm.comp harg).aestronglyMeasurable (ae_of_all _ fun x => hC _)
  have hint' (a : Fin k) : Integrable (fun x : S × (Fin K → ℝ) =>
      Ψ' (fun a => c a * σ x.1 + ∑ i, θ a i * x.2 i, x.1) a) (μ.prod γK) :=
    Integrable.of_bound ((measurable_pi_apply a).comp (hΨ'm.comp harg)).aestronglyMeasurable D
      (ae_of_all _ fun x => hD _ a)
  simp only [← integral_const_mul]
  rw [integral_prod _ hint]
  simp only [fun a => integral_prod _ ((hint' a).const_mul (θ a j))]
  rw [← integral_finsetSum _ fun a _ => ((hint' a).const_mul (θ a j)).integral_prod_left]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  beta_reduce
  simp only [integral_const_mul]
  exact integral_pi_gaussianReal_mul_comp_add_sum_mul θ j (Ψ := fun t => Ψ (t, v))
    (Ψ' := fun t => Ψ' (t, v)) (fun a => c a * σ v) (fun t => hΨ t v) (fun t => hC _)
    fun t a => hD _ a

/-- **The uniform law of large numbers along the iteration**: almost surely, weighted empirical
averages of a Lipschitz function of finitely many linear forms of the noises are close to their
expectations, along every bounded sequence of coefficients. -/
theorem ae_tendsto_average_comp_sum_mul {ι : Type*} [Fintype ι] {wt : S × (Fin K → ℝ) → ℝ}
    (hwtm : Measurable wt) (hwt : MemLp wt 2 (μ.prod γK)) {Ψ : (ι → ℝ) × S → ℝ}
    (hΨm : Measurable Ψ) (hσ : Measurable σ) {C : ℝ} {L : ℝ≥0} (hC : ∀ p, |Ψ p| ≤ C)
    (hL : ∀ v, LipschitzWith L fun t => Ψ (t, v)) (c : ι → ℝ) (R : ℝ) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => μ.prod γK, ∀ r : ℕ → ι → Fin K → ℝ,
      (∀ n, r n ∈ Metric.closedBall 0 R) →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (∑ i ∈ range n,
            wt (ω i) * Ψ (fun a => c a * σ (ω i).1 + ∑ j, r n a j * (ω i).2 j, (ω i).1)) -
          ∫ x, wt x * Ψ (fun a => c a * σ x.1 + ∑ j, r n a j * x.2 j, x.1) ∂μ.prod γK)
        atTop (𝓝 0) := by
  set ρ := μ.prod γK
  set F := fun (r : ι → Fin K → ℝ) (x : S × (Fin K → ℝ)) =>
    wt x * Ψ (fun a => c a * σ x.1 + ∑ j, r a j * x.2 j, x.1) with hF
  have hFm (r) : Measurable (F r) := hwtm.mul (hΨm.comp (by fun_prop))
  set e := fun x : S × (Fin K → ℝ) => |wt x| * ((L : ℝ) * ∑ j, |x.2 j|)
  have he : Measurable e := by fun_prop
  have hLip (x) (r r' : ι → Fin K → ℝ) : ‖F r x - F r' x‖ ≤ e x * dist r r' := by
    simp only [hF, e, ← mul_sub, norm_mul, Real.norm_eq_abs (wt x), mul_assoc]
    refine mul_le_mul_of_nonneg_left (((hL x.1).dist_le_mul _ _).trans ?_) (abs_nonneg _)
    refine mul_le_mul_of_nonneg_left ((dist_pi_le_iff (by positivity)).2 fun a => ?_)
      L.coe_nonneg
    rw [Real.dist_eq, add_sub_add_left_eq_sub, ← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [← sub_mul, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (r a) (r' a) j).trans (dist_le_pi_dist r r' a)
  have hei : Integrable e ρ := by
    have h1 : MemLp (fun x : S × (Fin K → ℝ) => (L : ℝ) * ∑ j, |x.2 j|) 2 ρ :=
      (memLp_finsetSum _ fun j _ => (memLp_snd_apply_prod_pi_gaussianReal j).abs).const_mul _
    exact hwt.abs.integrable_mul h1
  have hFi (r) : Integrable (F r) ρ :=
    (hwt.integrable one_le_two).mul_bdd (c := C) (hΨm.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun x => hC _)
  have heval (i : ℕ) : MeasurePreserving (fun ω : ℕ → S × (Fin K → ℝ) => ω i)
      (Measure.infinitePi fun _ : ℕ => ρ) ρ := measurePreserving_eval_infinitePi _ i
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → S × (Fin K → ℝ)) => ω i)
      (Measure.infinitePi fun _ : ℕ => ρ) := iIndepFun_infinitePi fun _ => measurable_id
  have hcomp {G : S × (Fin K → ℝ) → ℝ} (hG : Integrable G ρ) :
      Integrable (fun ω => G (ω 0)) (Measure.infinitePi fun _ : ℕ => ρ) :=
    (heval 0).integrable_comp_of_integrable hG
  have h := ae_forall_isCompact_tendsto_inv_smul_sum_sub (P := Measure.infinitePi fun _ : ℕ => ρ)
    (Y := fun i ω => ω i) (f := F) (e := e) (fun i j hij => hind.indepFun hij)
    (fun i => ⟨(heval i).aemeasurable, (heval 0).aemeasurable,
      by rw [(heval i).map_eq, (heval 0).map_eq]⟩)
    hFm hLip he (hcomp hei) fun r => hcomp (hFi r)
  filter_upwards [h] with ω hω r hr
  refine (hω _ (isCompact_closedBall 0 R) r hr).congr fun n => ?_
  have hi : ∫ ω, F (r n) (ω 0) ∂(Measure.infinitePi fun _ : ℕ => ρ) = ∫ x, F (r n) x ∂ρ := by
    conv_rhs => rw [← (heval 0).map_eq]
    exact (integral_map (heval 0).aemeasurable (hFm _).aestronglyMeasurable).symm
  rw [hi, smul_eq_mul]

/-- If the Gram matrices of the coefficients converge, then averages over the signal and the
noises converge to averages over the signal and a Gaussian vector with the limiting covariance. -/
theorem tendsto_integral_prod_pi_gaussianReal_comp_sum_mul {ι γ : Type*} [Fintype ι]
    [DecidableEq ι] {K : γ → Type*} [∀ n, Fintype (K n)] {l : Filter γ} {a : ∀ n, ι → K n → ℝ}
    {G : Matrix ι ι ℝ} (hG : G.PosSemidef)
    (h : Tendsto (fun n => Matrix.of fun r s => a n r ⬝ᵥ a n s) l (𝓝 G)) {Ψ : (ι → ℝ) × S → ℝ}
    (hΨm : Measurable Ψ) {C : ℝ} (hC : ∀ᵐ v ∂μ, ∀ t, |Ψ (t, v)| ≤ C)
    (hΨc : ∀ v, Continuous fun t => Ψ (t, v))
    (hσ : Measurable σ) (c : ι → ℝ) :
    Tendsto (fun n => ∫ x, Ψ (fun r => c r * σ x.1 + ∑ j, a n r j * x.2 j, x.1)
        ∂μ.prod (Measure.pi fun _ : K n => gaussianReal 0 1)) l
      (𝓝 (∫ q, Ψ (fun r => c r * σ q.1 + q.2 r, q.1) ∂μ.prod (multivariateGaussian 0 G))) := by
  set F := fun z : EuclideanSpace ℝ ι => ∫ v, Ψ (fun r => c r * σ v + z r, v) ∂μ
  have hm (z : ι → ℝ) : Measurable fun v => Ψ (fun r => c r * σ v + z r, v) :=
    hΨm.comp (by fun_prop)
  have hFc : Continuous F := by
    refine continuous_of_dominated (bound := fun _ => C) (fun z => (hm _).aestronglyMeasurable)
      (fun z => hC.mono fun v hv => hv _) (integrable_const C) (ae_of_all _ fun v => ?_)
    exact (hΨc v).comp (continuous_pi fun r => continuous_const.add (PiLp.continuous_apply 2 _ r))
  have hFC (z) : ‖F z‖ ≤ C :=
    (norm_integral_le_of_norm_le_const (μ := μ) (hC.mono fun v hv => hv _)).trans_eq (by simp)
  have hlim := tendsto_integral_dotProduct_pi_gaussianReal hG h
    (BoundedContinuousFunction.ofNormedAddCommGroup F hFc C hFC)
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] at hlim
  have hq : Integrable (fun q : S × EuclideanSpace ℝ ι =>
      Ψ (fun r => c r * σ q.1 + q.2 r, q.1)) (μ.prod (multivariateGaussian 0 G)) :=
    Integrable.of_bound (hΨm.comp (by fun_prop)).aestronglyMeasurable C
      (Measure.quasiMeasurePreserving_fst.ae (hC.mono fun v hv t => hv t) |>.mono fun _ h => h _)
  rw [integral_prod_symm _ hq]
  refine hlim.congr fun n => (integral_prod_symm _ ?_).symm
  exact Integrable.of_bound (hΨm.comp (by fun_prop)).aestronglyMeasurable C
    (Measure.quasiMeasurePreserving_fst.ae (hC.mono fun v hv t => hv t) |>.mono fun _ h => h _)

end Average

/-- The root mean square of the coordinates is the norm divided by the square root of the
dimension. -/
theorem sqrt_inv_mul_sum_sq_eq_norm_div {ι : Type*} [Fintype ι] (y : EuclideanSpace ℝ ι) :
    √((Fintype.card ι : ℝ)⁻¹ * ∑ i, y i ^ 2) = ‖y‖ / √(Fintype.card ι) := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, ← EuclideanSpace.real_norm_sq_eq,
    Real.sqrt_sq (norm_nonneg _), inv_mul_eq_div]

/-- Summable fourth moments give almost sure convergence to zero. -/
theorem ae_tendsto_zero_of_lintegral_pow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) {C : ℝ≥0}
    {b : ℕ → ℝ} (hb : Summable b)
    (h : ∀ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ 4) ∂P ≤ C * ENNReal.ofReal (b n)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 0) := by
  have hm (n : ℕ) : Measurable fun ω => ENNReal.ofReal (X n ω ^ 4) :=
    ((hX n).pow_const 4).ennreal_ofReal
  have hsum : ∫⁻ ω, ∑' n, ENNReal.ofReal (X n ω ^ 4) ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun n => (hm n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hb.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hm) hsum] with ω hω
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  simp only [Function.comp_def, ENNReal.toReal_zero] at h2
  have h3 : Tendsto (fun n => X n ω ^ 4) atTop (𝓝 0) :=
    h2.congr fun n => ENNReal.toReal_ofReal (by positivity)
  have h4 := h3.sqrt.sqrt
  simp only [Real.sqrt_zero] at h4
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 (h4.congr fun n => ?_)
  rw [Function.comp_apply, show X n ω ^ 4 = (X n ω ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq_eq_abs]

end ProbabilityTheory
