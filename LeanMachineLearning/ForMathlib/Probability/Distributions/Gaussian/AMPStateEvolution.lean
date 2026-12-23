/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiTranspose
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapProdFiberLaw
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPInduction

/-!
# State evolution of approximate message passing for the spiked Gaussian matrix

For a bounded i.i.d. signal and denoisers that are bounded with bounded Lipschitz derivative, the
empirical averages of the message passing iterates converge in probability to the expectations
given by the state evolution recursion, for every fixed number of iterations.

## Main results

* `ProbabilityTheory.tendsto_measureReal_ampField_goeAction_joint`: joint state evolution at
  finitely many times.
* `ProbabilityTheory.tendsto_measureReal_ampField_goeAction`: state evolution at one time.

## References

* E. Bolthausen, *An iterative construction of solutions of the TAP equations for the
  Sherrington-Kirkpatrick model*, Comm. Math. Phys. 325 (2014).
* M. Bayati and A. Montanari, *The dynamics of message passing on dense graphs*, IEEE Trans.
  Inform. Theory 57 (2011).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace Finset Filter Topology
open scoped RealInnerProductSpace NNReal Matrix

namespace ProbabilityTheory

/-! ### Typical realisations -/

section Random

variable {K : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {lam R : ℝ} {f f' : ℕ → ℝ → ℝ}
  {B L M : ℕ → ℝ≥0}

local notation "γK" => Measure.pi fun _ : Fin K => gaussianReal 0 1

local notation "𝐏" => Measure.infinitePi fun _ : ℕ => μ.prod γK

/-- The uniform law of large numbers for one linear form of the noises. -/
private theorem ae_tendsto_average_comp_sum_mul_one {wt : ℝ × (Fin K → ℝ) → ℝ}
    (hwtm : Measurable wt) (hwt : MemLp wt 2 (μ.prod γK)) {Ψ : ℝ × ℝ → ℝ} (hΨm : Measurable Ψ)
    {C : ℝ} {L : ℝ≥0} (hC : ∀ p, |Ψ p| ≤ C) (hL : ∀ v, LipschitzWith L fun t => Ψ (t, v))
    (c R : ℝ) :
    ∀ᵐ x ∂𝐏, ∀ r : ℕ → Fin K → ℝ, (∀ n, r n ∈ Metric.closedBall 0 R) →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (∑ i ∈ range n,
            wt (x i) * Ψ (c * (x i).1 + ∑ j, r n j * (x i).2 j, (x i).1)) -
          ∫ y, wt y * Ψ (c * y.1 + ∑ j, r n j * y.2 j, y.1) ∂μ.prod γK) atTop (𝓝 0) := by
  have h := ae_tendsto_average_comp_sum_mul (ι := Unit) (μ := μ) hwtm hwt
    (Ψ := fun p => Ψ (p.1 (), p.2)) (hΨm.comp (by fun_prop)) (C := C) (L := L) (fun p => hC _)
    (fun v => LipschitzWith.of_dist_le_mul fun t t' => ((hL v).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist t t' ()) L.coe_nonneg)) (fun _ => c) R
  filter_upwards [h] with x hx r hr
  refine hx (fun n _ => r n) fun n => ?_
  rw [mem_closedBall_zero_iff, pi_norm_const]
  exact mem_closedBall_zero_iff.1 (hr n)

/-- The first `n` samples are a signal of i.i.d. entries and independent standard Gaussian
vectors. -/
private theorem measurePreserving_ampSample (n : ℕ) :
    MeasurePreserving (fun x : ℕ → ℝ × (Fin K → ℝ) => (ampSignal x n, ampNoise x n)) 𝐏
      (((Measure.pi fun _ : Fin n => μ).map (WithLp.toLp 2)).prod
        (Measure.pi fun _ : Fin K => stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
  have h1 : MeasurePreserving (fun (x : ℕ → ℝ × (Fin K → ℝ)) (i : Fin n) => x i) 𝐏
      (Measure.pi fun _ : Fin n => μ.prod γK) := by
    refine ⟨by fun_prop, ?_⟩
    have hind : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ × (Fin K → ℝ)) => x i) 𝐏 :=
      iIndepFun_infinitePi fun _ => measurable_id
    have h := (iIndepFun_iff_map_fun_eq_pi_map
      fun i : Fin n => (measurable_pi_apply (i : ℕ)).aemeasurable).1
      (hind.precomp (g := fun i : Fin n => (i : ℕ)) Fin.val_injective)
    rw [h]
    exact congrArg _ (funext fun i => (measurePreserving_eval_infinitePi _ _).map_eq)
  have h2 := measurePreserving_arrowProdEquivProdArrow ℝ (Fin K → ℝ) (Fin n) (fun _ => μ)
    fun _ => γK
  have h3 := (MeasurePreserving.id (Measure.pi fun _ : Fin n => μ)).prod
    (measurePreserving_pi_pi_swap fun (_ : Fin n) (_ : Fin K) => gaussianReal 0 1)
  have h4 : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      (Measure.pi fun _ : Fin n => μ) ((Measure.pi fun _ : Fin n => μ).map (WithLp.toLp 2)) :=
    ⟨by fun_prop, rfl⟩
  have h5 : MeasurePreserving
      (fun (g : Fin K → Fin n → ℝ) j => (WithLp.toLp 2 (g j) : EuclideanSpace ℝ (Fin n)))
      (Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (Measure.pi fun _ : Fin K => stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    measurePreserving_pi _ _ fun _ => ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  exact (h4.prod h5).comp (h3.comp (h2.comp h1))

/-- The signal entries are almost surely bounded. -/
private theorem ae_abs_signal_le (hR : ∀ᵐ v ∂μ, |v| ≤ R) :
    ∀ᵐ x ∂𝐏, ∀ i, |(x i).1| ≤ R := by
  refine ae_all_iff.2 fun i => ?_
  have h : MeasurePreserving (fun x : ℕ → ℝ × (Fin K → ℝ) => (x i).1) 𝐏 μ :=
    measurePreserving_fst.comp (measurePreserving_eval_infinitePi _ i)
  exact ae_of_ae_map h.aemeasurable (h.map_eq.symm ▸ hR)

/-- The strong law for the squared norms of the noise vectors. -/
private theorem ae_noise_sq_le :
    ∀ᵐ x ∂𝐏, ∀ j : Fin K, ∃ C, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i : Fin n, (x i).2 j ^ 2 ≤ C := by
  refine ae_all_iff.2 fun j => ?_
  set F := fun y : ℝ × (Fin K → ℝ) => y.2 j ^ 2 with hF
  have hFm : Measurable F := by fun_prop
  have hFi : Integrable F (μ.prod γK) := (memLp_snd_apply_prod_pi_gaussianReal j).integrable_sq
  have heval (i : ℕ) : MeasurePreserving (fun x : ℕ → ℝ × (Fin K → ℝ) => x i) 𝐏 (μ.prod γK) :=
    measurePreserving_eval_infinitePi _ i
  have hind : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ × (Fin K → ℝ)) => x i) 𝐏 :=
    iIndepFun_infinitePi fun _ => measurable_id
  have h := strong_law_ae_real (μ := 𝐏) (fun i x => F (x i))
    ((heval 0).integrable_comp_of_integrable hFi)
    (fun i j' hij => (hind.indepFun hij).comp hFm hFm)
    fun i => IdentDistrib.comp ⟨(heval i).aemeasurable, (heval 0).aemeasurable,
      by rw [(heval i).map_eq, (heval 0).map_eq]⟩ hFm
  filter_upwards [h] with x hx
  refine ⟨(∫ y, F (y 0) ∂𝐏) + 1,
    (hx.eventually_le_const (lt_add_one _)).mono fun n hn => ?_⟩
  rw [Fin.sum_univ_eq_sum_range fun i => (x i).2 j ^ 2, inv_mul_eq_div]
  exact hn

/-- The queries of the iteration have overlaps with the noises tending to zero. -/
private theorem ae_tendsto_overlap (hf : ∀ k, Measurable (f k)) (hf' : ∀ k, Measurable (f' k))
    {Z : ∀ n, EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n)) →
      Fin K → EuclideanSpace ℝ (Fin n)} (hZm : ∀ n, Measurable (Z n))
    (hZ : ∀ n v g (k : Fin K), ampQuery lam f f' v (zeroExt (Z n (v, g))) k ≠ 0 →
      Z n (v, g) k = g k -
        ∑ l ∈ range k, ⟪ampQuery lam f f' v (zeroExt (Z n (v, g))) l, g k⟫ •
          ampQuery lam f f' v (zeroExt (Z n (v, g))) l +
        (√2 - 1) • ⟪ampQuery lam f f' v (zeroExt (Z n (v, g))) k, g k⟫ •
          ampQuery lam f f' v (zeroExt (Z n (v, g))) k +
        ∑ l ∈ range k, ⟪zeroExt (Z n (v, g)) l, ampQuery lam f f' v (zeroExt (Z n (v, g))) k⟫ •
          ampQuery lam f f' v (zeroExt (Z n (v, g))) l) (j : Fin K) {l : ℕ} (hl : l ≤ (j : ℕ)) :
    ∀ᵐ x ∂𝐏, Tendsto (fun n => ⟪ampQuery lam f f' (ampSignal x n)
        (zeroExt (Z n (ampSignal x n, ampNoise x n))) l, ampNoise x n j⟫ / √n) atTop (𝓝 0) := by
  set F := fun (n : ℕ) (p : EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n))) =>
    ampQuery lam f f' p.1 (zeroExt (Z n p)) l with hF
  have hFm (n) : Measurable (F n) :=
    measurable_ampQuery hf hf' measurable_fst (hZm n) l
  have hXm (n) : Measurable fun p : EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n))
      => ⟪F n p, p.2 j⟫ / √n := by
    have h : Measurable fun p : EuclideanSpace ℝ (Fin n) ×
        (Fin K → EuclideanSpace ℝ (Fin n)) => ⟪F n p, p.2 j⟫ :=
      Measurable.inner (hFm n) ((measurable_pi_apply j).comp measurable_snd)
    exact h.div_const _
  have hcausal (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) (g) (y) :
      F n (v, Function.update g j y) = F n (v, g) := by
    have hw (g' : Fin K → EuclideanSpace ℝ (Fin n)) (i : ℕ) (hi : i < (j : ℕ)) :=
      zeroExt_recursion (hZ n v g') i (hi.trans j.isLt)
    refine (ampQuery_eq_of_recursion (j := j) (hw g) (hw (Function.update g j y))
      (fun i hi => ?_) l hl).symm
    have hiK : i < K := hi.trans j.isLt
    have h1 : zeroExt g i = g ⟨i, hiK⟩ := zeroExt_apply g ⟨i, hiK⟩
    have h2 : zeroExt (Function.update g j y) i = Function.update g j y ⟨i, hiK⟩ :=
      zeroExt_apply (Function.update g j y) ⟨i, hiK⟩
    rw [h1, h2, Function.update_of_ne (Fin.ne_of_val_ne hi.ne)]
  refine ae_tendsto_zero_of_lintegral_pow_four_le (C := 3) (fun n => ?_) fun n => ?_
  · exact (hXm n).comp (measurePreserving_ampSample (μ := μ) n).measurable
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n)) =>
      ENNReal.ofReal ((⟪F n p, p.2 j⟫ / √n) ^ 4) := ((hXm n).pow_const 4).ennreal_ofReal
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin n => μ).map (WithLp.toLp 2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine ((measurePreserving_ampSample (μ := μ) n).lintegral_comp hm).trans_le ?_
  rw [lintegral_prod _ hm.aemeasurable]
  refine (lintegral_mono fun v => ?_).trans
    ((lintegral_const _).trans_le (by rw [measure_univ, mul_one]))
  have hpow (g : Fin K → EuclideanSpace ℝ (Fin n)) :
      ENNReal.ofReal ((⟪F n (v, g), g j⟫ / √n) ^ 4) =
        ENNReal.ofReal (⟪F n (v, g), g j⟫ ^ 4) * ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), div_pow, show (√(n : ℝ)) ^ 4 = (n : ℝ) ^ 2 by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)], mul_one_div]
  have hFv : Measurable fun g => F n (v, g) := (hFm n).comp measurable_prodMk_left
  simp only [hpow]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  gcongr
  refine lintegral_inner_pow_four_pi_stdGaussian_le j hFv (hcausal n v) fun g => ?_
  simp only [hF, ampQuery_def]
  exact norm_gramSchmidtNormed_le _

/-- The empirical averages needed in the induction converge uniformly. -/
private theorem ae_average (hR : ∀ᵐ v ∂μ, |v| ≤ R) (hB : ∀ k x, |f k x| ≤ B k)
    (hf : ∀ k x, HasDerivAt (f k) (f' k x) x) (hL : ∀ k x, |f' k x| ≤ L k)
    (hM : ∀ k, LipschitzWith (M k) (f' k)) :
    ∀ᵐ x ∂𝐏, ∀ k ≤ K, ∀ (wt : ℝ × (Fin K → ℝ) → ℝ) (Ψ : ℝ × ℝ → ℝ),
      (wt = (fun _ => 1) ∨ wt = Prod.fst ∨ ∃ j, wt = fun y => y.2 j) →
      (Ψ = (fun p => f k p.1) ∨ Ψ = (fun p => f k p.1 ^ 2) ∨ Ψ = fun p => f' k p.1) → k < K →
      ∀ r : ℕ → Fin K → ℝ, (∀ n, r n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ))) →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (∑ i ∈ range n,
          wt (x i) * Ψ ((ampStateEvolution μ lam f k).1 * (x i).1 + ∑ j, r n j * (x i).2 j,
            (x i).1)) -
        ∫ y, wt y * Ψ ((ampStateEvolution μ lam f k).1 * y.1 + ∑ j, r n j * y.2 j, y.1)
          ∂μ.prod γK) atTop (𝓝 0) := by
  refine ae_all_iff.2 fun k => eventually_imp_distrib_left.2 fun _ => ?_
  have hS : ({fun _ => 1, Prod.fst} ∪ Set.range fun (j : Fin K) (y : ℝ × (Fin K → ℝ)) =>
      y.2 j).Countable := ((Set.toFinite _).union (Set.finite_range _)).countable
  have hT : ({fun p => f k p.1, fun p => f k p.1 ^ 2, fun p => f' k p.1} :
      Set (ℝ × ℝ → ℝ)).Countable := (Set.toFinite _).countable
  have hfm : Measurable (f k) := (lipschitzWith_denoiser hB hf hL k).1.continuous.measurable
  have hf'm : Measurable (f' k) := (hM k).continuous.measurable
  have h := (ae_ball_iff hS).2 fun wt hwt => (ae_ball_iff hT).2 fun Ψ hΨ =>
    show ∀ᵐ x ∂𝐏, ∀ r : ℕ → Fin K → ℝ,
        (∀ n, r n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ))) →
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (∑ i ∈ range n,
            wt (x i) * Ψ ((ampStateEvolution μ lam f k).1 * (x i).1 + ∑ j, r n j * (x i).2 j,
              (x i).1)) -
          ∫ y, wt y * Ψ ((ampStateEvolution μ lam f k).1 * y.1 + ∑ j, r n j * y.2 j, y.1)
            ∂μ.prod γK) atTop (𝓝 0) by
      have hwt' : Measurable wt ∧ MemLp wt 2 (μ.prod γK) := by
        rcases hwt with (rfl | rfl) | ⟨j, rfl⟩
        · exact ⟨measurable_const, memLp_const 1⟩
        · exact ⟨measurable_fst, MemLp.of_bound measurable_fst.aestronglyMeasurable R
            (Measure.quasiMeasurePreserving_fst.ae hR)⟩
        · exact ⟨by fun_prop, memLp_snd_apply_prod_pi_gaussianReal j⟩
      rcases hΨ with rfl | rfl | rfl
      · exact ae_tendsto_average_comp_sum_mul_one hwt'.1 hwt'.2 (hfm.comp measurable_fst)
          (C := B k)
          (L := L k) (fun p => hB k _) (fun _ => (lipschitzWith_denoiser hB hf hL k).1) _ _
      · exact ae_tendsto_average_comp_sum_mul_one hwt'.1 hwt'.2
          ((hfm.comp measurable_fst).pow_const 2)
          (C := (B k : ℝ) ^ 2) (L := 2 * B k * L k) (fun p => by
            rw [abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hB k _) 2)
          (fun _ => (lipschitzWith_denoiser hB hf hL k).2) _ _
      · exact ae_tendsto_average_comp_sum_mul_one hwt'.1 hwt'.2 (hf'm.comp measurable_fst)
          (C := L k)
          (L := M k) (fun p => hL k _) (fun _ => hM k) _ _
  filter_upwards [h] with x hx wt Ψ hwt hΨ _ r hr
  refine hx wt ?_ Ψ ?_ r hr
  · rcases hwt with rfl | rfl | ⟨j, rfl⟩
    exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr rfl), Or.inr ⟨j, rfl⟩]
  · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hΨ

/-- Almost surely, the average of a test function of the simulated iteration at several times
converges to its joint state evolution value. -/
private theorem ae_tendsto_joint_average {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ι → ℕ)
    (hτ : ∀ a, τ a ≤ K) (hR : ∀ᵐ v ∂μ, |v| ≤ R) (hB : ∀ k x, |f k x| ≤ B k)
    (hf : ∀ k x, HasDerivAt (f k) (f' k x) x) (hL : ∀ k x, |f' k x| ≤ L k)
    (hM : ∀ k, LipschitzWith (M k) (f' k))
    {Z : ∀ n, EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n)) →
      Fin K → EuclideanSpace ℝ (Fin n)} (hZm : ∀ n, Measurable (Z n))
    (hZ : ∀ n v g (k : Fin K), ampQuery lam f f' v (zeroExt (Z n (v, g))) k ≠ 0 →
      Z n (v, g) k = g k -
        ∑ l ∈ range k, ⟪ampQuery lam f f' v (zeroExt (Z n (v, g))) l, g k⟫ •
          ampQuery lam f f' v (zeroExt (Z n (v, g))) l +
        (√2 - 1) • ⟪ampQuery lam f f' v (zeroExt (Z n (v, g))) k, g k⟫ •
          ampQuery lam f f' v (zeroExt (Z n (v, g))) k +
        ∑ l ∈ range k, ⟪zeroExt (Z n (v, g)) l, ampQuery lam f f' v (zeroExt (Z n (v, g))) k⟫ •
          ampQuery lam f f' v (zeroExt (Z n (v, g))) l)
    {ψ : (ι → ℝ) × ℝ → ℝ} (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0}
    (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v)) :
    ∀ᵐ x ∂𝐏, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n,
        ψ (fun a => ampField lam f f' (answerAction (zeroExt (Z n (ampSignal x n, ampNoise x n))))
          (ampSignal x n) (τ a) i, (x i).1)) atTop
      (𝓝 (∫ q, ψ (fun a => (ampStateEvolution μ lam f (τ a)).1 * q.1 + q.2 a, q.1)
        ∂μ.prod (multivariateGaussian 0 (Matrix.of fun a b =>
          ampCovariance μ lam f (τ a) (τ b))))) := by
  have hfm (k) : Measurable (f k) := (lipschitzWith_denoiser hB hf hL k).1.continuous.measurable
  have hf'm (k) : Measurable (f' k) := (hM k).continuous.measurable
  set w := fun (x : ℕ → ℝ × (Fin K → ℝ)) (n : ℕ) =>
    zeroExt (Z n (ampSignal x n, ampNoise x n)) with hw
  have hov : ∀ᵐ x ∂𝐏, ∀ j : Fin K, ∀ l ≤ (j : ℕ), Tendsto (fun n =>
      ⟪ampQuery lam f f' (ampSignal x n) (w x n) l, ampNoise x n j⟫ / √n) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun l => eventually_imp_distrib_left.2 fun hl => ?_
    exact ae_tendsto_overlap hfm hf'm hZm hZ j hl
  have hpair : ∀ᵐ x ∂𝐏, ∀ s < K, ∀ t < K, ∀ r : ℕ → Fin 2 → Fin K → ℝ,
      (∀ n, r n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ))) →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (∑ i ∈ range n, 1 *
          (f s ((ampStateEvolution μ lam f (![s, t] 0)).1 * (x i).1 + ∑ j, r n 0 j * (x i).2 j) *
            f t ((ampStateEvolution μ lam f (![s, t] 1)).1 * (x i).1 +
              ∑ j, r n 1 j * (x i).2 j))) -
        ∫ y, 1 * (f s ((ampStateEvolution μ lam f (![s, t] 0)).1 * y.1 + ∑ j, r n 0 j * y.2 j) *
            f t ((ampStateEvolution μ lam f (![s, t] 1)).1 * y.1 + ∑ j, r n 1 j * y.2 j))
          ∂μ.prod γK) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun s => eventually_imp_distrib_left.2 fun _ =>
      ae_all_iff.2 fun t => eventually_imp_distrib_left.2 fun _ => ?_
    exact ae_tendsto_average_comp_sum_mul (ι := Fin 2) measurable_const (memLp_const 1)
      (Ψ := fun p => f s (p.1 0) * f t (p.1 1)) (by fun_prop) (C := B s * B t)
      (fun p => by
        rw [abs_mul]
        exact mul_le_mul (hB s _) (hB t _) (abs_nonneg _) (B s).coe_nonneg)
      (fun _ => lipschitzWith_denoiser_mul hB hf hL s t)
      (fun a => (ampStateEvolution μ lam f (![s, t] a)).1) _
  filter_upwards [ae_abs_signal_le (K := K) hR, ae_noise_sq_le (K := K) (μ := μ), hov,
    ae_average (K := K) (lam := lam) hR hB hf hL hM, hpair,
    ae_tendsto_average_comp_sum_mul (K := K) (μ := μ) (wt := fun _ => 1) measurable_const
      (memLp_const 1) hψm hψC hψL (fun a => (ampStateEvolution μ lam f (τ a)).1)
      (∑ i ∈ range K, (B i : ℝ))]
    with x h1 h2 h3 h4 h5 h6
  have ht : IsAmpTypical μ lam R f f' B x (w x) := by
    refine ⟨h1, h2, h3, fun n j h0 => ?_, h4⟩
    rw [hw]
    simp only [zeroExt_apply (Z n (ampSignal x n, ampNoise x n)) j]
    exact hZ n (ampSignal x n) (ampNoise x n) j h0
  have hc := isAmpClose_of_isAmpTypical ht hR hB hf hL hM
  refine tendsto_joint_average τ hτ hB (fun a => hc _ (hτ a)) ?_ hψm hψC hψL h6
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  exact tendsto_ampCoeff_dotProduct hB hf hL hc h5 _ _ (hτ a) (hτ b)

end Random

/-! ### State evolution -/

/-- Events about the history of the iteration have the same probability for the matrix iteration
and for its Gaussian representation. -/
private theorem prod_stdGaussian_ampField_eq {lam : ℝ} {f f' : ℕ → ℝ → ℝ}
    (hf : ∀ k, Measurable (f k)) (hf' : ∀ k, Measurable (f' k)) {n k : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n)))
    {Z : EuclideanSpace ℝ (Fin n) × (Fin k → EuclideanSpace ℝ (Fin n)) →
      Fin k → EuclideanSpace ℝ (Fin n)} (hZm : Measurable Z)
    (hmap : ∀ v, (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n))).map
        (fun G (j : Fin (k + 1)) => ampField lam f f' (goeAction G) v j) =
      (Measure.pi fun _ : Fin k => stdGaussian (EuclideanSpace ℝ (Fin n))).map
        fun g (j : Fin (k + 1)) => ampField lam f f' (answerAction (zeroExt (Z (v, g)))) v j)
    {S : Set (EuclideanSpace ℝ (Fin n) × (Fin (k + 1) → EuclideanSpace ℝ (Fin n)))}
    (hS : MeasurableSet S) :
    (ν.prod (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n))))
        {p | (p.1, fun j : Fin (k + 1) => ampField lam f f' (goeAction p.2) p.1 j) ∈ S} =
      (ν.prod (Measure.pi fun _ : Fin k => stdGaussian (EuclideanSpace ℝ (Fin n))))
        {p | (p.1, fun j : Fin (k + 1) =>
          ampField lam f f' (answerAction (zeroExt (Z p))) p.1 j) ∈ S} := by
  have hgoe : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n × Fin n) =>
      fun j : Fin (k + 1) => ampField lam f f' (goeAction p.2) p.1 j := by
    refine Measurable.of_eval fun j => ?_
    refine measurable_ampField hf hf' measurable_fst (fun m hm i => ?_) j
    simp only [goeAction_apply]
    exact (measurable_goeMul measurable_snd (hm i)).const_smul (√(Fintype.card (Fin n)))⁻¹
  have hans : Measurable fun p : EuclideanSpace ℝ (Fin n) ×
      (Fin k → EuclideanSpace ℝ (Fin n)) => fun j : Fin (k + 1) =>
      ampField lam f f' (answerAction (zeroExt (Z p))) p.1 j :=
    Measurable.of_eval fun j => measurable_ampField_answerAction hf hf' measurable_fst hZm j
  have h := Measure.map_prodMk_prod_congr ν hgoe hans (ae_of_all _ hmap)
  have h' := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin n) ×
    (Fin (k + 1) → EuclideanSpace ℝ (Fin n))) => m S) h
  rw [Measure.map_apply (measurable_fst.prodMk hgoe) hS,
    Measure.map_apply (measurable_fst.prodMk hans) hS] at h'
  exact h'

/-- **Joint state evolution** for approximate message passing with the spiked Gaussian matrix: for
a bounded i.i.d. signal and bounded denoisers with bounded Lipschitz derivatives, the empirical
average of a test function of the iterates at finitely many times `τ a` and of the signal converges
in probability to its expectation under `μ_{τ a} V + Z_a`, where `Z` is a centered Gaussian vector
with the state evolution covariances. -/
theorem tendsto_measureReal_ampField_goeAction_joint {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {lam R : ℝ} {f f' : ℕ → ℝ → ℝ} {B L M : ℕ → ℝ≥0} (hR : ∀ᵐ v ∂μ, |v| ≤ R)
    (hB : ∀ k x, |f k x| ≤ B k) (hf : ∀ k x, HasDerivAt (f k) (f' k x) x)
    (hL : ∀ k x, |f' k x| ≤ L k) (hM : ∀ k, LipschitzWith (M k) (f' k)) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (τ : ι → ℕ) {ψ : (ι → ℝ) × ℝ → ℝ} (hψm : Measurable ψ) {C : ℝ}
    (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0} (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (((Measure.pi fun _ : Fin n => μ).map (WithLp.toLp 2)).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n)))).real
          {p | ε ≤ |(n : ℝ)⁻¹ * ∑ i, ψ (fun a => ampField lam f f' (goeAction p.2) p.1 (τ a) i,
              p.1 i) -
            ∫ q, ψ (fun a => (ampStateEvolution μ lam f (τ a)).1 * q.1 + q.2 a, q.1)
              ∂μ.prod (multivariateGaussian 0 (Matrix.of fun a b =>
                ampCovariance μ lam f (τ a) (τ b)))|}) atTop (𝓝 0) := by
  have hfm (k) : Measurable (f k) := (lipschitzWith_denoiser hB hf hL k).1.continuous.measurable
  have hf'm (k) : Measurable (f' k) := (hM k).continuous.measurable
  set K := univ.sup τ
  have hτ (a) : τ a ≤ K := le_sup (mem_univ a)
  choose Z hZm hZ hmap using fun n =>
    exists_ampField_representation (ι := Fin n) (lam := lam) hfm hf'm K
  set E := ∫ q, ψ (fun a => (ampStateEvolution μ lam f (τ a)).1 * q.1 + q.2 a, q.1)
    ∂μ.prod (multivariateGaussian 0 (Matrix.of fun a b => ampCovariance μ lam f (τ a) (τ b)))
  set P := Measure.infinitePi fun _ : ℕ => μ.prod (Measure.pi fun _ : Fin K => gaussianReal 0 1)
  set w := fun (x : ℕ → ℝ × (Fin K → ℝ)) (n : ℕ) =>
    zeroExt (Z n (ampSignal x n, ampNoise x n)) with hw
  set X := fun (n : ℕ) (x : ℕ → ℝ × (Fin K → ℝ)) => (n : ℝ)⁻¹ * ∑ i : Fin n,
    ψ (fun a => ampField lam f f' (answerAction (w x n)) (ampSignal x n) (τ a) i, (x i).1) with hX
  have hXae : ∀ᵐ x ∂P, Tendsto (fun n => X n x) atTop (𝓝 E) :=
    ae_tendsto_joint_average τ hτ hR hB hf hL hM hZm hZ hψm hψC hψL
  have hXm (n) : Measurable (X n) := by
    have h (a : ι) := measurable_ampField_answerAction (lam := lam) (f := f) (f' := f') hfm hf'm
      (x := fun x => ampSignal x n) (w := fun x => Z n (ampSignal x n, ampNoise x n))
      (measurePreserving_ampSample (μ := μ) n).measurable.fst
      ((hZm n).comp (measurePreserving_ampSample (μ := μ) n).measurable) (τ a)
    refine (Finset.measurable_sum _ fun i _ => hψm.comp ?_).const_mul _
    exact (Measurable.of_eval fun a => (PiLp.continuous_apply 2 _ i).measurable.comp (h a)).prodMk
      (by fun_prop)
  have hmeas := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae
    (fun n => (hXm n).aestronglyMeasurable) hXae) ε hε
  have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas
  refine h0.congr fun n => ?_
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin n => μ).map (WithLp.toLp 2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  set S := {q : EuclideanSpace ℝ (Fin n) × (Fin (K + 1) → EuclideanSpace ℝ (Fin n)) |
    ε ≤ |(n : ℝ)⁻¹ * ∑ i, ψ (fun a => q.2 ⟨τ a, Nat.lt_succ_of_le (hτ a)⟩ i, q.1 i) - E|} with hS
  have hSm : MeasurableSet S := by
    refine measurableSet_le measurable_const
      (continuous_abs.measurable.comp (Measurable.sub_const ?_ _))
    refine (Finset.measurable_sum _ fun i _ => hψm.comp ?_).const_mul _
    have h : Measurable fun y : EuclideanSpace ℝ (Fin n) => y i :=
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable
    exact (Measurable.of_eval fun a => h.comp ((measurable_pi_apply
      (⟨τ a, Nat.lt_succ_of_le (hτ a)⟩ : Fin (K + 1))).comp measurable_snd)).prodMk
      (h.comp measurable_fst)
  have h1 := prod_stdGaussian_ampField_eq hfm hf'm
    ((Measure.pi fun _ : Fin n => μ).map (WithLp.toLp 2)) (hZm n) (hmap n) hSm
  have hans : Measurable fun p : EuclideanSpace ℝ (Fin n) ×
      (Fin K → EuclideanSpace ℝ (Fin n)) => fun j : Fin (K + 1) =>
      ampField lam f f' (answerAction (zeroExt (Z n p))) p.1 j :=
    Measurable.of_eval fun j =>
      measurable_ampField_answerAction hfm hf'm measurable_fst (hZm n) j
  have h2 := (measurePreserving_ampSample (μ := μ) (K := K) n).measure_preimage
    (((measurable_fst.prodMk hans) hSm).nullMeasurableSet)
  exact congrArg ENNReal.toReal (h2.trans h1.symm)

/-- **State evolution** for approximate message passing with the spiked Gaussian matrix: for a
bounded i.i.d. signal and bounded denoisers with bounded Lipschitz derivatives, the empirical
average of a test function of the `k`-th iterate and the signal converges in probability to its
expectation under `μ_k V + τ_k Z`. -/
theorem tendsto_measureReal_ampField_goeAction {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {lam R : ℝ} {f f' : ℕ → ℝ → ℝ} {B L M : ℕ → ℝ≥0} (hR : ∀ᵐ v ∂μ, |v| ≤ R)
    (hB : ∀ k x, |f k x| ≤ B k) (hf : ∀ k x, HasDerivAt (f k) (f' k x) x)
    (hL : ∀ k x, |f' k x| ≤ L k) (hM : ∀ k, LipschitzWith (M k) (f' k)) (k : ℕ)
    {ψ : ℝ × ℝ → ℝ} (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0}
    (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (((Measure.pi fun _ : Fin n => μ).map (WithLp.toLp 2)).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n)))).real
          {p | ε ≤ |(n : ℝ)⁻¹ * ∑ i, ψ (ampField lam f f' (goeAction p.2) p.1 k i, p.1 i) -
            ∫ q, ψ ((ampStateEvolution μ lam f k).1 * q.1 +
              (ampStateEvolution μ lam f k).2 * q.2, q.1) ∂μ.prod (gaussianReal 0 1)|})
      atTop (𝓝 0) := by
  have h := tendsto_measureReal_ampField_goeAction_joint (lam := lam) hR hB hf hL hM
    (ι := Unit) (fun _ => k) (ψ := fun p => ψ (p.1 (), p.2)) (hψm.comp (by fun_prop))
    (fun p => hψC _) (fun v => LipschitzWith.of_dist_le_mul fun t t' =>
      ((hψL v).dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (dist_le_pi_dist t t' ()) Lψ.coe_nonneg)) hε
  have hfm (k) : Measurable (f k) := (lipschitzWith_denoiser hB hf hL k).1.continuous.measurable
  set τ := (ampStateEvolution μ lam f k).2 with hτ
  have hS : (Matrix.of fun _ _ : Unit => ampCovariance μ lam f k k) =
      Matrix.of fun _ _ : Unit => τ ^ 2 := by rw [ampCovariance_self μ lam hfm]
  have hm : Measurable fun z : ℝ => (WithLp.toLp 2 fun _ : Unit => τ * z) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (by fun_prop)
  have hmap := Measure.map_prod_map μ (gaussianReal 0 1) measurable_id hm
  rw [Measure.map_id] at hmap
  have hE : ∫ q, ψ ((ampStateEvolution μ lam f k).1 * q.1 + q.2 (), q.1)
        ∂μ.prod (multivariateGaussian (0 : EuclideanSpace ℝ Unit)
          (Matrix.of fun _ _ => ampCovariance μ lam f k k)) =
      ∫ q, ψ ((ampStateEvolution μ lam f k).1 * q.1 + τ * q.2, q.1)
        ∂μ.prod (gaussianReal 0 1) := by
    have hF : Measurable fun q : ℝ × EuclideanSpace ℝ Unit =>
        ψ ((ampStateEvolution μ lam f k).1 * q.1 + q.2 (), q.1) :=
      hψm.comp (by fun_prop)
    rw [hS, multivariateGaussian_const_sq, hmap,
      integral_map (measurable_id.prodMap hm).aemeasurable hF.aestronglyMeasurable]
    rfl
  simpa only [hE] using h

end ProbabilityTheory
