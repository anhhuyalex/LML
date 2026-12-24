/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import TauCeti.Analysis.Calculus.SecondDerivative
public import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.PiNormPow
public import LeanMachineLearning.ForMathlib.Probability.Moments.ReweightedMean
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.MixedConcentration

/-!
# Large-width limit of the kernel covariance and of the posterior mean kernel

For a deep linear network with mixing whose widths grow with a scale `r → ∞` such that
`r / n⁽ˡ⁾ → α_l`, the rescaled covariance `r Cov(K⁽ˡ⁾_ab, K⁽ˡ⁾_cd)` of the kernels converges to the
solution of a linear recursion over the layers. Consequently, for any smooth bounded reweighting
`w` of the kernel, such as the marginal likelihood of Bayesian regression with a linear readout,
the reweighted mean kernel is the prior mean plus `Dw(k)(W⁽ˡ⁾_ab) / (r w(k))` up to `o(1/r)`.
This is the content of the first order kernel correction (D.176) of the thesis of
Zavatone-Veth, proved here at every depth, for every mixing and every smooth reweighting; this
generality is not in the thesis.

## Main results

* `NeuralNetwork.DeepLinear.tendsto_mul_covariance_mixedLinearLaw`
* `NeuralNetwork.DeepLinear.tendsto_mul_reweighted_kernel_sub_mixedLinearLaw`
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal

namespace NeuralNetwork.DeepLinear

variable {A C I : Type*} [Fintype C] [Nonempty C] (Cw : ℝ≥0) (τ : C → A → A) {v : C → ℝ}
  (n : I → ℕ → ℕ) (D : (i : I) → A → Fin (n i 0) → ℝ) {G : Matrix A A ℝ}
  {k : ℕ → A → A → ℝ}

private lemma integral_normalizedGram_eq_of_recursion (hv : ∀ c, 0 ≤ v c)
    (hn : ∀ i ℓ, 0 < n i ℓ) (hG : ∀ i, normalizedGram (D i) = G) (hk0 : ∀ a b, k 0 a b = G a b)
    (hk : ∀ ℓ a b, k (ℓ + 1) a b = Cw * ∑ e, v e * k ℓ (τ e a) (τ e b)) (i : I) (ℓ : ℕ) :
    ∀ a b, ∫ y, normalizedGram y a b ∂mixedLinearLaw Cw τ v (n i) (D i) ℓ = k ℓ a b := by
  induction ℓ with
  | zero =>
    intro a b
    rw [integral_normalizedGram_mixedLinearLaw Cw τ (n i) (D i) hv (hn i), hk0, ← hG i,
      Function.iterate_zero_apply]
  | succ ℓ ih =>
    intro a b
    rw [integral_normalizedGram_mixedLinearLaw_succ Cw τ (n i) (D i) hv (hn i) ℓ, hk]
    simp_rw [ih]

omit [Nonempty C] in
private lemma integral_normalizedGram_mul_mixedLinearLaw_zero (hG : ∀ i, normalizedGram (D i) = G)
    (i : I) (a b c d : A) :
    ∫ z, normalizedGram z a b * normalizedGram z c d ∂mixedLinearLaw Cw τ v (n i) (D i) 0
      = G a b * G c d := by
  have h : Measurable fun x : A → Fin (n i 0) → ℝ =>
      normalizedGram x a b * normalizedGram x c d := by
    fun_prop
  rw [mixedLinearLaw_zero, integral_dirac' _ _ h.stronglyMeasurable, hG i]

/-- **Large-width limit of the kernel covariance.** Let the widths grow with a scale `r → ∞` such
that `r / n⁽ˡ⁺¹⁾ → α l`, with fixed input kernel `G`, let `k` be the mean kernel recursion and let
`W` solve the linear recursion driven by the Wishart terms. Then
`r (E[K⁽ˡ⁾_ab K⁽ˡ⁾_cd] - k⁽ˡ⁾_ab k⁽ˡ⁾_cd) → W⁽ˡ⁾_abcd`. -/
theorem tendsto_mul_covariance_mixedLinearLaw (hv : ∀ c, 0 ≤ v c) (hn : ∀ i ℓ, 0 < n i ℓ)
    (hG : ∀ i, normalizedGram (D i) = G) (hk0 : ∀ a b, k 0 a b = G a b)
    (hk : ∀ ℓ a b, k (ℓ + 1) a b = Cw * ∑ e, v e * k ℓ (τ e a) (τ e b))
    {l : Filter I} {r : I → ℝ} (hr : Tendsto r l atTop) {α : ℕ → ℝ}
    (hα : ∀ ℓ, Tendsto (fun i => r i / n i (ℓ + 1)) l (𝓝 (α ℓ)))
    {W : ℕ → A → A → A → A → ℝ} (hW0 : ∀ a b c d, W 0 a b c d = 0)
    (hW : ∀ ℓ a b c d, W (ℓ + 1) a b c d = (Cw : ℝ) ^ 2 * ∑ e, ∑ f, v e * v f *
      (W ℓ (τ e a) (τ e b) (τ f c) (τ f d)
        + α ℓ * (k ℓ (τ e a) (τ e c) * k ℓ (τ f b) (τ f d)
          + k ℓ (τ e a) (τ e d) * k ℓ (τ f b) (τ f c))))
    (ℓ : ℕ) (a b c d : A) :
    Tendsto (fun i => r i *
      (∫ z, normalizedGram z a b * normalizedGram z c d ∂mixedLinearLaw Cw τ v (n i) (D i) ℓ
        - k ℓ a b * k ℓ c d)) l (𝓝 (W ℓ a b c d)) := by
  induction ℓ generalizing a b c d with
  | zero =>
    refine tendsto_const_nhds.congr fun i => ?_
    rw [hW0, integral_normalizedGram_mul_mixedLinearLaw_zero Cw τ n D hG, hk0, hk0, sub_self,
      mul_zero]
  | succ ℓ ih =>
    set M := fun i a b c d =>
      ∫ z, normalizedGram z a b * normalizedGram z c d ∂mixedLinearLaw Cw τ v (n i) (D i) ℓ
      with hM
    have hMlim : ∀ a b c d, Tendsto (fun i => M i a b c d) l (𝓝 (k ℓ a b * k ℓ c d)) := by
      intro a b c d
      have h := ((ih a b c d).mul hr.inv_tendsto_atTop).add_const (k ℓ a b * k ℓ c d)
      rw [mul_zero, zero_add] at h
      refine h.congr' ((hr.eventually_gt_atTop 0).mono fun i hi => ?_)
      simp only [Pi.inv_apply, hM]
      field_simp
      ring
    have hstep : ∀ i, r i *
        (∫ z, normalizedGram z a b * normalizedGram z c d
            ∂mixedLinearLaw Cw τ v (n i) (D i) (ℓ + 1) - k (ℓ + 1) a b * k (ℓ + 1) c d)
        = (Cw : ℝ) ^ 2 * ∑ e, ∑ f, v e * v f *
          (r i * (M i (τ e a) (τ e b) (τ f c) (τ f d)
              - k ℓ (τ e a) (τ e b) * k ℓ (τ f c) (τ f d))
            + r i / n i (ℓ + 1) * (M i (τ e a) (τ e c) (τ f b) (τ f d)
              + M i (τ e a) (τ e d) (τ f b) (τ f c))) := by
      intro i
      have hkk : k (ℓ + 1) a b * k (ℓ + 1) c d = (Cw : ℝ) ^ 2 * ∑ e, ∑ f, v e * v f *
          (k ℓ (τ e a) (τ e b) * k ℓ (τ f c) (τ f d)) := by
        rw [hk, hk, mul_mul_mul_comm, ← sq, Finset.sum_mul_sum]
        simp_rw [mul_mul_mul_comm]
      rw [integral_normalizedGram_mul_normalizedGram_mixedLinearLaw_succ Cw τ (n i) (D i) hv (hn i),
        hkk, ← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm, Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [hM]
      ring
    rw [hW]
    refine (Tendsto.const_mul _ (tendsto_finsetSum _ fun e _ =>
      tendsto_finsetSum _ fun f _ => Tendsto.const_mul _ ?_)).congr fun i => (hstep i).symm
    exact (ih _ _ _ _).add ((hα ℓ).mul ((hMlim _ _ _ _).add (hMlim _ _ _ _)))

section Reweighted

variable [Fintype A]

/-- The centred kernel is small in fourth moment, uniformly in the batch entries. -/
private lemma exists_integral_norm_sub_pow_four_le (hv : ∀ c, 0 ≤ v c) (g : ℝ) (ℓ : ℕ) :
    ∃ B : ℝ, ∀ (n : ℕ → ℕ) (D : A → Fin (n 0) → ℝ), (∀ a, normalizedGram D a a ≤ g) →
      ∀ m : ℕ, 0 < m → (∀ j, m ≤ n j) → ∀ y : A → A → ℝ,
      (∀ a b, ∫ z, normalizedGram z a b ∂mixedLinearLaw Cw τ v n D ℓ = y a b) →
      ∫ z, ‖(fun a b => normalizedGram z a b) - y‖ ^ 4 ∂mixedLinearLaw Cw τ v n D ℓ
        ≤ B / m ^ 2 := by
  obtain ⟨B, hB⟩ := exists_integral_sub_pow_four_mixedLinearLaw_le Cw τ hv g ℓ
  refine ⟨∑ _a : A, ∑ _b : A, B, fun n D hg m hm0 hm y hy => ?_⟩
  have hi : ∀ a b, Integrable (fun z : A → Fin (n ℓ) → ℝ => (normalizedGram z a b - y a b) ^ 4)
      (mixedLinearLaw Cw τ v n D ℓ) := fun a b => by
    have h := ((memLp_normalizedGram_mixedLinearLaw (v := v) Cw τ n D ℓ a b).sub
      (memLp_const (y a b))).integrable_norm_pow (p := 4) (by norm_num)
    simpa [Even.pow_abs (show Even 4 by decide)] using h
  have hle : ∀ z : A → Fin (n ℓ) → ℝ, ‖(fun a b => normalizedGram z a b) - y‖ ^ 4
      ≤ ∑ a, ∑ b, (normalizedGram z a b - y a b) ^ 4 := fun z => by
    refine (Pi.norm_pow_le_sum_norm_pow _ four_ne_zero).trans
      (Finset.sum_le_sum fun a _ => ?_)
    refine (Pi.norm_pow_le_sum_norm_pow _ four_ne_zero).trans_eq
      (Finset.sum_congr rfl fun b _ => ?_)
    rw [Real.norm_eq_abs, Even.pow_abs (show Even 4 by decide)]
    rfl
  have hsum := integrable_finsetSum Finset.univ fun a _ =>
    integrable_finsetSum Finset.univ fun b _ => hi a b
  refine (integral_mono_of_nonneg (.of_forall fun z => by positivity) hsum
    (.of_forall hle)).trans ?_
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  simp_rw [integral_finsetSum _ fun b _ => hi _ b, Finset.sum_div]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  rw [← hy a b]
  exact hB n D hg m hm0 hm a b

/-- The rescaled fourth moment of the centred kernel is bounded along widths at least `m` with
`r ≤ c m`. -/
private lemma exists_eventually_sq_mul_integral_norm_sub_pow_four_le (hv : ∀ c, 0 ≤ v c)
    (hG : ∀ i, normalizedGram (D i) = G) {l : Filter I} {r : I → ℝ} (hr : Tendsto r l atTop)
    {c : ℝ} (hrm : ∀ᶠ i in l, ∃ m : ℕ, 0 < m ∧ (∀ j, m ≤ n i j) ∧ r i ≤ c * m) (ℓ : ℕ)
    {y : A → A → ℝ}
    (hy : ∀ i a b, ∫ z, normalizedGram z a b ∂mixedLinearLaw Cw τ v (n i) (D i) ℓ = y a b) :
    ∃ B : ℝ, ∀ᶠ i in l, r i ^ 2 * ∫ z, ‖(fun a b => normalizedGram z a b) - y‖ ^ 4
      ∂mixedLinearLaw Cw τ v (n i) (D i) ℓ ≤ B := by
  obtain ⟨B, hB⟩ := exists_integral_norm_sub_pow_four_le (A := A) Cw τ hv (∑ a, |G a a|) ℓ
  refine ⟨c ^ 2 * max B 0, ?_⟩
  filter_upwards [hrm, hr.eventually_ge_atTop 0] with i ⟨m, hm0, hm, hrc⟩ hr0
  have hg : ∀ a, normalizedGram (D i) a a ≤ ∑ a, |G a a| := fun a => by
    rw [hG i]
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |G a a|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a))
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  refine (mul_le_mul (pow_le_pow_left₀ hr0 hrc 2)
    ((hB (n i) (D i) hg m hm0 hm y (hy i)).trans
      (div_le_div_of_nonneg_right (le_max_left B 0) (by positivity)))
    (integral_nonneg fun z => by positivity) (by positivity)).trans_eq ?_
  field_simp

/-- The rescaled covariance of the centred kernel entry `ab` with the whole kernel converges. -/
private lemma tendsto_smul_integral_smul_centred (hv : ∀ c, 0 ≤ v c) (hn : ∀ i ℓ, 0 < n i ℓ)
    (hG : ∀ i, normalizedGram (D i) = G) (hk0 : ∀ a b, k 0 a b = G a b)
    (hk : ∀ ℓ a b, k (ℓ + 1) a b = Cw * ∑ e, v e * k ℓ (τ e a) (τ e b))
    {l : Filter I} {r : I → ℝ} (hr : Tendsto r l atTop) {α : ℕ → ℝ}
    (hα : ∀ ℓ, Tendsto (fun i => r i / n i (ℓ + 1)) l (𝓝 (α ℓ)))
    {W : ℕ → A → A → A → A → ℝ} (hW0 : ∀ a b c d, W 0 a b c d = 0)
    (hW : ∀ ℓ a b c d, W (ℓ + 1) a b c d = (Cw : ℝ) ^ 2 * ∑ e, ∑ f, v e * v f *
      (W ℓ (τ e a) (τ e b) (τ f c) (τ f d)
        + α ℓ * (k ℓ (τ e a) (τ e c) * k ℓ (τ f b) (τ f d)
          + k ℓ (τ e a) (τ e d) * k ℓ (τ f b) (τ f c))))
    (ℓ : ℕ) (a b : A) :
    Tendsto (fun i => r i • ∫ z, (normalizedGram z a b - k ℓ a b)
      • ((fun a b => normalizedGram z a b) - k ℓ) ∂mixedLinearLaw Cw τ v (n i) (D i) ℓ)
      l (𝓝 (W ℓ a b)) := by
  have hmean := fun i => integral_normalizedGram_eq_of_recursion Cw τ n D hv hn hG hk0 hk i ℓ
  have h4 : ∀ i a b, MemLp (fun z : A → Fin (n i ℓ) → ℝ => normalizedGram z a b) 4
      (mixedLinearLaw Cw τ v (n i) (D i) ℓ) := fun i =>
    memLp_normalizedGram_mixedLinearLaw Cw τ (n i) (D i) ℓ
  have h2 := fun i a b => (h4 i a b).mono_exponent (p := 2) (by norm_num)
  refine tendsto_pi_nhds.2 fun c => tendsto_pi_nhds.2 fun d =>
    (tendsto_mul_covariance_mixedLinearLaw Cw τ n D hv hn hG hk0 hk hr hα hW0 hW
      ℓ a b c d).congr fun i => ?_
  have hsmul : Integrable (fun z => (normalizedGram z a b - k ℓ a b)
      • ((fun a b => normalizedGram z a b) - k ℓ)) (mixedLinearLaw Cw τ v (n i) (D i) ℓ) :=
    memLp_one_iff_integrable.1 (((h2 i a b).sub (memLp_const _)).smul
      (((MemLp.of_eval fun a => MemLp.of_eval fun b => h2 i a b).sub (memLp_const _))))
  rw [Pi.smul_apply, Pi.smul_apply, eval_integral fun c => hsmul.eval c,
    eval_integral fun d => (hsmul.eval c).eval d]
  have h := covariance_eq_sub (h2 i a b) (h2 i c d)
  rw [covariance, hmean, hmean] at h
  exact congrArg _ h.symm

/-- **Posterior mean kernel to first order**, (D.176) at every depth. Let the widths be at least
`m` with `r ≤ c m`, and let `w` be a reweighting of the kernel which is bounded on positive
semidefinite matrices, `C²` at the mean kernel `k⁽ˡ⁾` and nonzero there. Then
`r (E[K_ab w(K)] / E[w(K)] - k⁽ˡ⁾_ab) → Dw(k⁽ˡ⁾)(W⁽ˡ⁾_ab) / w(k⁽ˡ⁾)`. -/
theorem tendsto_mul_reweighted_kernel_sub_mixedLinearLaw (hv : ∀ c, 0 ≤ v c)
    (hn : ∀ i ℓ, 0 < n i ℓ) (hG : ∀ i, normalizedGram (D i) = G) (hk0 : ∀ a b, k 0 a b = G a b)
    (hk : ∀ ℓ a b, k (ℓ + 1) a b = Cw * ∑ e, v e * k ℓ (τ e a) (τ e b))
    {l : Filter I} {r : I → ℝ} (hr : Tendsto r l atTop) {α : ℕ → ℝ}
    (hα : ∀ ℓ, Tendsto (fun i => r i / n i (ℓ + 1)) l (𝓝 (α ℓ))) {c : ℝ}
    (hrm : ∀ᶠ i in l, ∃ m : ℕ, 0 < m ∧ (∀ j, m ≤ n i j) ∧ r i ≤ c * m)
    {W : ℕ → A → A → A → A → ℝ} (hW0 : ∀ a b c d, W 0 a b c d = 0)
    (hW : ∀ ℓ a b c d, W (ℓ + 1) a b c d = (Cw : ℝ) ^ 2 * ∑ e, ∑ f, v e * v f *
      (W ℓ (τ e a) (τ e b) (τ f c) (τ f d)
        + α ℓ * (k ℓ (τ e a) (τ e c) * k ℓ (τ f b) (τ f d)
          + k ℓ (τ e a) (τ e d) * k ℓ (τ f b) (τ f c))))
    (ℓ : ℕ) {w : (A → A → ℝ) → ℝ} {M : ℝ} (hw : ContDiffAt ℝ 2 w (k ℓ)) (hwm : Measurable w)
    (hwb : ∀ t : A → A → ℝ, (Matrix.of t).PosSemidef → ‖w t‖ ≤ M) (hwk : w (k ℓ) ≠ 0)
    (a b : A) :
    Tendsto (fun i => r i *
      ((∫ z, normalizedGram z a b * w (fun a b => normalizedGram z a b)
            ∂mixedLinearLaw Cw τ v (n i) (D i) ℓ)
          / (∫ z, w (fun a b => normalizedGram z a b) ∂mixedLinearLaw Cw τ v (n i) (D i) ℓ)
        - k ℓ a b)) l (𝓝 (fderiv ℝ w (k ℓ) (W ℓ a b) / w (k ℓ))) := by
  classical
  have hmean := fun i => integral_normalizedGram_eq_of_recursion Cw τ n D hv hn hG hk0 hk i ℓ
  have h4 : ∀ i a b, MemLp (fun z : A → Fin (n i ℓ) → ℝ => normalizedGram z a b) 4
      (mixedLinearLaw Cw τ v (n i) (D i) ℓ) := fun i =>
    memLp_normalizedGram_mixedLinearLaw Cw τ (n i) (D i) ℓ
  have h2 := fun i a b => (h4 i a b).mono_exponent (p := 2) (by norm_num)
  have hY : ∀ i, MemLp (fun z : A → Fin (n i ℓ) → ℝ => (fun a b => normalizedGram z a b) - k ℓ) 4
      (mixedLinearLaw Cw τ v (n i) (D i) ℓ) := fun i =>
    (MemLp.of_eval fun a => MemLp.of_eval fun b => h4 i a b).sub (memLp_const _)
  obtain ⟨B, hBr⟩ := exists_eventually_sq_mul_integral_norm_sub_pow_four_le Cw τ n D hv hG
    hr hrm ℓ hmean
  have hvec := tendsto_smul_integral_smul_centred Cw τ n D hv hn hG hk0 hk hr hα hW0 hW ℓ a b
  refine tendsto_mul_reweighted_mean_sub (E := A → A → ℝ) (y := k ℓ)
    (Y := fun i z a b => normalizedGram z a b) (s := {t | (Matrix.of t).PosSemidef})
    (A := W ℓ a b a b + 1) (B := B) hw hwm hwb hwk hr
    (fun i => .of_forall fun z => normalizedGram_posSemidef z) (fun i => h2 i a b) hY
    (fun i => hmean i a b) ?_ hBr ?_
  · refine ((tendsto_mul_covariance_mixedLinearLaw Cw τ n D hv hn hG hk0 hk hr hα hW0 hW
      ℓ a b a b).eventually_le_const (lt_add_one _)).mono fun i hi => ?_
    have h := covariance_eq_sub (h2 i a b) (h2 i a b)
    rw [covariance, hmean] at h
    simp_rw [sq]
    exact (congrArg (r i * ·) h).trans_le hi
  · have hsmul : ∀ i, Integrable (fun z => (normalizedGram z a b - k ℓ a b)
        • ((fun a b => normalizedGram z a b) - k ℓ))
        (mixedLinearLaw Cw τ v (n i) (D i) ℓ) := fun i => memLp_one_iff_integrable.1
      (((h2 i a b).sub (memLp_const _)).smul ((hY i).mono_exponent (p := 2) (by norm_num)))
    refine (((fderiv ℝ w (k ℓ)).continuous.tendsto _).comp hvec).congr fun i => ?_
    rw [Function.comp_apply, map_smul, ← (fderiv ℝ w (k ℓ)).integral_comp_comm (hsmul i)]
    simp only [map_smul, smul_eq_mul]

private lemma bilinear_eq_sum_single [DecidableEq A]
    (H : (A → A → ℝ) →L[ℝ] (A → A → ℝ) →L[ℝ] ℝ) (u t : A → A → ℝ) :
    H u t = ∑ c, ∑ d, u c d * H (Pi.single c (Pi.single d 1)) t := by
  have hu : u = ∑ c, ∑ d, u c d • Pi.single c (Pi.single d (1 : ℝ)) := by
    ext a b
    simp [Finset.sum_apply, Pi.single_apply, ite_apply]
  conv_lhs => rw [hu]
  simp [map_sum]

omit [Nonempty C] in
/-- The limit of a rescaled quadratic form of the centred kernel. -/
private lemma tendsto_mul_integral_bilinear_centred [DecidableEq A] {l : Filter I} {r : I → ℝ}
    {ℓ : ℕ} {V : A → A → A → A → ℝ}
    (hY : ∀ i, MemLp (fun z => (fun a b => normalizedGram z a b) - k ℓ) 2
      (mixedLinearLaw Cw τ v (n i) (D i) ℓ))
    (hvec : ∀ a b, Tendsto (fun i => r i • ∫ z, (normalizedGram z a b - k ℓ a b)
      • ((fun a b => normalizedGram z a b) - k ℓ) ∂mixedLinearLaw Cw τ v (n i) (D i) ℓ)
      l (𝓝 (V a b)))
    (H : (A → A → ℝ) →L[ℝ] (A → A → ℝ) →L[ℝ] ℝ) :
    Tendsto (fun i => r i * ∫ z, H ((fun a b => normalizedGram z a b) - k ℓ)
        ((fun a b => normalizedGram z a b) - k ℓ) ∂mixedLinearLaw Cw τ v (n i) (D i) ℓ) l
      (𝓝 (∑ c, ∑ d, H (Pi.single c (Pi.single d 1)) (V c d))) := by
  set L := fun c d : A => H (Pi.single c (Pi.single d 1))
  refine (tendsto_finsetSum Finset.univ fun c _ => tendsto_finsetSum Finset.univ fun d _ =>
    ((L c d).continuous.tendsto _).comp (hvec c d)).congr fun i => ?_
  have hsmul : ∀ c d : A, Integrable (fun z => (normalizedGram z c d - k ℓ c d)
      • ((fun a b => normalizedGram z a b) - k ℓ))
      (mixedLinearLaw Cw τ v (n i) (D i) ℓ) := fun c d => memLp_one_iff_integrable.1
    ((((hY i).eval c).eval d).smul (hY i))
  have hint : ∀ c d : A, Integrable (fun z => (normalizedGram z c d - k ℓ c d)
      * L c d ((fun a b => normalizedGram z a b) - k ℓ))
      (mixedLinearLaw Cw τ v (n i) (D i) ℓ) := fun c d =>
    (((hY i).eval c).eval d).integrable_mul ((L c d).comp_memLp' (hY i))
  simp_rw [bilinear_eq_sum_single H ((fun a b => normalizedGram _ a b) - k ℓ), Pi.sub_apply]
  rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hint c d,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ fun d _ => hint c d, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Function.comp_apply, map_smul, ← (L c d).integral_comp_comm (hsmul c d), smul_eq_mul]
  simp only [map_smul, smul_eq_mul]

/-- **Posterior mean of any smooth observable of the kernel to first order.** In the setting of
`tendsto_mul_reweighted_kernel_sub_mixedLinearLaw`, let also `g` grow at most quadratically on
positive semidefinite matrices and be `C²` at `k⁽ˡ⁾`. Then `r (E[g(K) w(K)] / E[w(K)] - g(k⁽ˡ⁾))`
  tends to
half the covariance `W` paired with the Hessian of `g`, plus `W` paired with
`Dg ⊗ Dw / w`. -/
theorem tendsto_mul_reweighted_observable_sub_mixedLinearLaw [DecidableEq A]
    (hv : ∀ c, 0 ≤ v c)
    (hn : ∀ i ℓ, 0 < n i ℓ) (hG : ∀ i, normalizedGram (D i) = G) (hk0 : ∀ a b, k 0 a b = G a b)
    (hk : ∀ ℓ a b, k (ℓ + 1) a b = Cw * ∑ e, v e * k ℓ (τ e a) (τ e b))
    {l : Filter I} {r : I → ℝ} (hr : Tendsto r l atTop) {α : ℕ → ℝ}
    (hα : ∀ ℓ, Tendsto (fun i => r i / n i (ℓ + 1)) l (𝓝 (α ℓ))) {c : ℝ}
    (hrm : ∀ᶠ i in l, ∃ m : ℕ, 0 < m ∧ (∀ j, m ≤ n i j) ∧ r i ≤ c * m)
    {W : ℕ → A → A → A → A → ℝ} (hW0 : ∀ a b c d, W 0 a b c d = 0)
    (hW : ∀ ℓ a b c d, W (ℓ + 1) a b c d = (Cw : ℝ) ^ 2 * ∑ e, ∑ f, v e * v f *
      (W ℓ (τ e a) (τ e b) (τ f c) (τ f d)
        + α ℓ * (k ℓ (τ e a) (τ e c) * k ℓ (τ f b) (τ f d)
          + k ℓ (τ e a) (τ e d) * k ℓ (τ f b) (τ f c))))
    (ℓ : ℕ) {g w : (A → A → ℝ) → ℝ} {Mg Mw : ℝ} (hg : ContDiffAt ℝ 2 g (k ℓ))
    (hgm : Measurable g)
    (hgb : ∀ t : A → A → ℝ, (Matrix.of t).PosSemidef → ‖g t‖ ≤ Mg * (1 + ‖t - k ℓ‖ ^ 2))
    (hw : ContDiffAt ℝ 2 w (k ℓ)) (hwm : Measurable w)
    (hwb : ∀ t : A → A → ℝ, (Matrix.of t).PosSemidef → ‖w t‖ ≤ Mw) (hwk : w (k ℓ) ≠ 0) :
    Tendsto (fun i => r i *
      ((∫ z, g (fun a b => normalizedGram z a b) * w (fun a b => normalizedGram z a b)
            ∂mixedLinearLaw Cw τ v (n i) (D i) ℓ)
          / (∫ z, w (fun a b => normalizedGram z a b) ∂mixedLinearLaw Cw τ v (n i) (D i) ℓ)
        - g (k ℓ))) l
      (𝓝 ((∑ a, ∑ b, fderiv ℝ (fderiv ℝ g) (k ℓ) (Pi.single a (Pi.single b 1)) (W ℓ a b)) / 2
        + (∑ a, ∑ b, fderiv ℝ g (k ℓ) (Pi.single a (Pi.single b 1))
            * fderiv ℝ w (k ℓ) (W ℓ a b)) / w (k ℓ))) := by
  have hmean := fun i => integral_normalizedGram_eq_of_recursion Cw τ n D hv hn hG hk0 hk i ℓ
  have h4 : ∀ i a b, MemLp (fun z : A → Fin (n i ℓ) → ℝ => normalizedGram z a b) 4
      (mixedLinearLaw Cw τ v (n i) (D i) ℓ) := fun i =>
    memLp_normalizedGram_mixedLinearLaw Cw τ (n i) (D i) ℓ
  have hY : ∀ i, MemLp (fun z : A → Fin (n i ℓ) → ℝ => (fun a b => normalizedGram z a b) - k ℓ) 4
      (mixedLinearLaw Cw τ v (n i) (D i) ℓ) := fun i =>
    (MemLp.of_eval fun a => MemLp.of_eval fun b => h4 i a b).sub (memLp_const _)
  obtain ⟨B, hBr⟩ := exists_eventually_sq_mul_integral_norm_sub_pow_four_le Cw τ n D hv hG
    hr hrm ℓ hmean
  have hcentred : ∀ i, ∫ z, ((fun a b => normalizedGram z a b) - k ℓ)
      ∂mixedLinearLaw Cw τ v (n i) (D i) ℓ = 0 := fun i => by
    have hint := (hY i).integrable (by norm_num)
    ext a b
    rw [eval_integral fun a => hint.eval a, eval_integral fun b => (hint.eval a).eval b]
    simp only [Pi.sub_apply, Pi.zero_apply]
    rw [integral_sub (((h4 i a b).integrable (by norm_num))) (integrable_const _), hmean,
      integral_const, probReal_univ, one_smul, sub_self]
  have hquad := tendsto_mul_integral_bilinear_centred Cw τ n D (l := l) (r := r)
    (fun i => (hY i).mono_exponent (p := 2) (by norm_num))
    (tendsto_smul_integral_smul_centred Cw τ n D hv hn hG hk0 hk hr hα hW0 hW ℓ)
  refine tendsto_mul_reweighted_mean_comp_sub (E := A → A → ℝ) (y := k ℓ)
    (Y := fun i z a b => normalizedGram z a b) (s := {t | (Matrix.of t).PosSemidef}) (B := B)
    hg hgm hgb hw hwm hwb hwk hr
    (fun i => .of_forall fun z => normalizedGram_posSemidef z) hY hcentred hBr
    (hquad _) ?_
  exact hquad ((fderiv ℝ g (k ℓ)).smulRight (fderiv ℝ w (k ℓ)))

/-- **The first order reweighted covariance of two kernel observables.** In the setting of
`tendsto_mul_reweighted_observable_sub_mixedLinearLaw`, for observables of at most linear growth,
`r` times the covariance of `g₁(K)` and `g₂(K)` under the law reweighted by `w(K)` tends to
`∑ Dg₁(k)[e_ab] Dg₂(k)[W_ab]`, symmetrized. The weight does not enter. -/
theorem tendsto_mul_reweighted_covariance_mixedLinearLaw [DecidableEq A]
    (hv : ∀ c, 0 ≤ v c)
    (hn : ∀ i ℓ, 0 < n i ℓ) (hG : ∀ i, normalizedGram (D i) = G) (hk0 : ∀ a b, k 0 a b = G a b)
    (hk : ∀ ℓ a b, k (ℓ + 1) a b = Cw * ∑ e, v e * k ℓ (τ e a) (τ e b))
    {l : Filter I} {r : I → ℝ} (hr : Tendsto r l atTop) {α : ℕ → ℝ}
    (hα : ∀ ℓ, Tendsto (fun i => r i / n i (ℓ + 1)) l (𝓝 (α ℓ))) {c : ℝ}
    (hrm : ∀ᶠ i in l, ∃ m : ℕ, 0 < m ∧ (∀ j, m ≤ n i j) ∧ r i ≤ c * m)
    {W : ℕ → A → A → A → A → ℝ} (hW0 : ∀ a b c d, W 0 a b c d = 0)
    (hW : ∀ ℓ a b c d, W (ℓ + 1) a b c d = (Cw : ℝ) ^ 2 * ∑ e, ∑ f, v e * v f *
      (W ℓ (τ e a) (τ e b) (τ f c) (τ f d)
        + α ℓ * (k ℓ (τ e a) (τ e c) * k ℓ (τ f b) (τ f d)
          + k ℓ (τ e a) (τ e d) * k ℓ (τ f b) (τ f c))))
    (ℓ : ℕ) {g₁ g₂ w : (A → A → ℝ) → ℝ} {M₁ M₂ Mw : ℝ} (hg₁ : ContDiffAt ℝ 2 g₁ (k ℓ))
    (hg₁m : Measurable g₁)
    (hg₁b : ∀ t : A → A → ℝ, (Matrix.of t).PosSemidef → ‖g₁ t‖ ≤ M₁ * (1 + ‖t - k ℓ‖))
    (hg₂ : ContDiffAt ℝ 2 g₂ (k ℓ)) (hg₂m : Measurable g₂)
    (hg₂b : ∀ t : A → A → ℝ, (Matrix.of t).PosSemidef → ‖g₂ t‖ ≤ M₂ * (1 + ‖t - k ℓ‖))
    (hw : ContDiffAt ℝ 2 w (k ℓ)) (hwm : Measurable w)
    (hwb : ∀ t : A → A → ℝ, (Matrix.of t).PosSemidef → ‖w t‖ ≤ Mw) (hwk : w (k ℓ) ≠ 0) :
    let law := fun i => mixedLinearLaw Cw τ v (n i) (D i) ℓ
    let E := fun (i : I) (f : (A → A → ℝ) → ℝ) =>
      (∫ z, f (fun a b => normalizedGram z a b) * w (fun a b => normalizedGram z a b) ∂law i)
        / (∫ z, w (fun a b => normalizedGram z a b) ∂law i)
    Tendsto (fun i => r i * (E i (fun t => g₁ t * g₂ t) - E i g₁ * E i g₂)) l
      (𝓝 ((∑ a, ∑ b, (fderiv ℝ g₁ (k ℓ) (Pi.single a (Pi.single b 1))
            * fderiv ℝ g₂ (k ℓ) (W ℓ a b)
          + fderiv ℝ g₂ (k ℓ) (Pi.single a (Pi.single b 1))
            * fderiv ℝ g₁ (k ℓ) (W ℓ a b))) / 2)) := by
  intro law E
  have key := fun (g : (A → A → ℝ) → ℝ) (M : ℝ) hg hgm hgb =>
    tendsto_mul_reweighted_observable_sub_mixedLinearLaw Cw τ n D hv hn hG hk0 hk hr hα hrm
      hW0 hW ℓ (g := g) (w := w) (Mg := M) (Mw := Mw) hg hgm hgb hw hwm hwb hwk
  have hquad : ∀ x : ℝ, 0 ≤ x → 1 + x ≤ 2 * (1 + x ^ 2) := fun x _ => by
    nlinarith [sq_nonneg (x - 1)]
  have hM : ∀ {g : (A → A → ℝ) → ℝ} {M : ℝ},
      (∀ t : A → A → ℝ, (Matrix.of t).PosSemidef → ‖g t‖ ≤ M * (1 + ‖t - k ℓ‖)) →
      ∀ t : A → A → ℝ, (Matrix.of t).PosSemidef →
        ‖g t‖ ≤ 2 * max M 0 * (1 + ‖t - k ℓ‖ ^ 2) := fun hb t ht => by
    refine (hb t ht).trans ?_
    calc _ ≤ max _ 0 * (2 * (1 + ‖t - k ℓ‖ ^ 2)) :=
          mul_le_mul (le_max_left _ _) (hquad _ (norm_nonneg _)) (by positivity)
            (le_max_right _ _)
      _ = _ := by ring
  have h₁ := key g₁ _ hg₁ hg₁m (hM hg₁b)
  have h₂ := key g₂ _ hg₂ hg₂m (hM hg₂b)
  have h₁₂ := key (fun t => g₁ t * g₂ t) (2 * (max M₁ 0 * max M₂ 0)) (hg₁.mul hg₂)
    (hg₁m.mul hg₂m) fun t ht => by
      have hx := norm_nonneg (t - k ℓ)
      have b : ∀ {g : (A → A → ℝ) → ℝ} {M : ℝ}, ‖g t‖ ≤ M * (1 + ‖t - k ℓ‖) →
          ‖g t‖ ≤ max M 0 * (1 + ‖t - k ℓ‖) := fun h =>
        h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      rw [norm_mul]
      refine (mul_le_mul (b (hg₁b t ht)) (b (hg₂b t ht)) (norm_nonneg _)
        (mul_nonneg (le_max_right _ _) (by positivity))).trans ?_
      have h2 : (1 + ‖t - k ℓ‖) * (1 + ‖t - k ℓ‖) ≤ 2 * (1 + ‖t - k ℓ‖ ^ 2) := by
        nlinarith [sq_nonneg (‖t - k ℓ‖ - 1)]
      calc _ = max M₁ 0 * max M₂ 0 * ((1 + ‖t - k ℓ‖) * (1 + ‖t - k ℓ‖)) := by ring
        _ ≤ max M₁ 0 * max M₂ 0 * (2 * (1 + ‖t - k ℓ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (le_max_right _ _) (le_max_right _ _))
        _ = _ := by ring
  have hE₂ : Tendsto (fun i => E i g₂) l (𝓝 (g₂ (k ℓ))) := by
    have h := (h₂.mul (tendsto_inv_atTop_zero.comp hr)).add_const (g₂ (k ℓ))
    rw [mul_zero, zero_add] at h
    refine h.congr' ((hr.eventually_gt_atTop 0).mono fun i hi => ?_)
    simp only [Function.comp_apply, E, law]
    field_simp
    ring
  have h := (h₁₂.sub (h₁.mul hE₂)).sub (h₂.const_mul (g₁ (k ℓ)))
  refine (h.congr fun i => by simp only [E, law]; ring).trans_eq (congrArg 𝓝 ?_)
  have hD : ∀ u, fderiv ℝ (fun t => g₁ t * g₂ t) (k ℓ) u
      = g₁ (k ℓ) * fderiv ℝ g₂ (k ℓ) u + g₂ (k ℓ) * fderiv ℝ g₁ (k ℓ) u := fun u => by
    rw [fderiv_fun_mul (hg₁.differentiableAt (by norm_num)) (hg₂.differentiableAt (by norm_num))]
    rfl
  have hD2 := fun u z => TauCeti.fderiv_fderiv_fun_mul_apply hg₁ hg₂ u z
  simp only [hD, hD2, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  field_simp
  ring

end Reweighted

end NeuralNetwork.DeepLinear
