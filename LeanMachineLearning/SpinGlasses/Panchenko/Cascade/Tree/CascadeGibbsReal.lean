/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.Cascade.BolthausenSznitman.CascadeInvariance
public import LeanMachineLearning.SpinGlasses.Gaussian.GaussianIBPCountable
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SignedToReal
public import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProd

/-!
# Real-valued Gibbs series for the Ruelle cascade (no definitions, only lemmas)

The Gibbs average of a real observable of `K` replicas for the weights `W(α) = w(α) exp (t g(α))`
is the series `∑_σ (∏_k W(σ_k) / ∑_α W(α)) Φ(σ)`; this is the form in which countable Gaussian
integration by parts is stated. For nonnegative finite observables it is the real part of the
quotient of `[0, ∞]`-valued sums used in the Bolthausen--Sznitman invariance, and an observable
whose absolute value has a finite average is the difference of its positive and negative parts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SpinGlasses

/-- **From quotients in `[0, ∞]` to real Gibbs series.** For finite weights and a finite
observable the real part of the quotient `∑_σ ∏_k w(σ_k) F(σ) / (∑ w)^{|K|}` is the series
`∑_σ ∏_k (w(σ_k) / ∑ w) F(σ)` of the real parts. -/
theorem toReal_tsum_prod_div_eq_tsum {α K : Type*} [Fintype K] (w : α → ℝ≥0∞)
    (hw : ∀ a, w a ≠ ∞) (F : (K → α) → ℝ≥0∞) (hF : ∀ σ, F σ ≠ ∞) :
    ((∑' σ : K → α, (∏ k, w (σ k)) * F σ) / (∑' a, w a) ^ Fintype.card K).toReal =
      ∑' σ : K → α, (∏ k, (w (σ k)).toReal / ∑' b, (w b).toReal) * (F σ).toReal := by
  rw [ENNReal.toReal_div, ENNReal.tsum_toReal_eq (fun σ => ENNReal.mul_ne_top
    (ENNReal.prod_ne_top fun k _ => hw _) (hF σ)), ENNReal.toReal_pow,
    ENNReal.tsum_toReal_eq hw, ← tsum_div_const]
  refine tsum_congr fun σ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_prod, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ]
  ring

/-- If the quotient series in `[0, ∞]` has a finite numerator, the real series is summable. -/
theorem summable_prod_div_toReal {α K : Type*} [Fintype K] (w : α → ℝ≥0∞)
    (F : (K → α) → ℝ≥0∞)
    (hfin : ∑' σ : K → α, (∏ k, w (σ k)) * F σ ≠ ∞) :
    Summable fun σ : K → α => (∏ k, (w (σ k)).toReal / ∑' b, (w b).toReal) * (F σ).toReal := by
  have h := (ENNReal.summable_toReal hfin).div_const ((∑' b, (w b).toReal) ^ Fintype.card K)
  refine h.congr fun σ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_prod, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ]
  ring

/-- **A real Gibbs series is absolutely convergent as soon as the Gibbs average of the absolute
value of the observable has a finite numerator**, and then it is the difference of the real parts of
the Gibbs averages of the positive and negative parts. -/
theorem summable_and_tsum_prod_div_mul_eq {α K : Type*} [Fintype K] (w : α → ℝ≥0∞)
    (hw : ∀ a, w a ≠ ∞) (Φ : (K → α) → ℝ)
    (hfin : ∑' σ : K → α, (∏ k, w (σ k)) * ‖Φ σ‖ₑ ≠ ∞) :
    Summable (fun σ : K → α => (∏ k, (w (σ k)).toReal / ∑' b, (w b).toReal) * Φ σ) ∧
    ∑' σ : K → α, (∏ k, (w (σ k)).toReal / ∑' b, (w b).toReal) * Φ σ =
      ((∑' σ : K → α, (∏ k, w (σ k)) * ENNReal.ofReal (Φ σ)) /
        (∑' a, w a) ^ Fintype.card K).toReal -
      ((∑' σ : K → α, (∏ k, w (σ k)) * ENNReal.ofReal (-Φ σ)) /
        (∑' a, w a) ^ Fintype.card K).toReal := by
  have s1 := summable_prod_div_toReal w (fun σ => ENNReal.ofReal (Φ σ)) (ne_top_of_le_ne_top hfin
    (tsum_le_tsum fun σ => mul_le_mul_right (Real.ofReal_le_enorm _) _))
  have s2 := summable_prod_div_toReal w (fun σ => ENNReal.ofReal (-Φ σ)) (ne_top_of_le_ne_top hfin
    (tsum_le_tsum fun σ => mul_le_mul_right ((Real.ofReal_le_enorm _).trans_eq (enorm_neg _)) _))
  have e : ∀ σ : K → α, (∏ k, (w (σ k)).toReal / ∑' b, (w b).toReal) * Φ σ =
      (∏ k, (w (σ k)).toReal / ∑' b, (w b).toReal) * (ENNReal.ofReal (Φ σ)).toReal -
      (∏ k, (w (σ k)).toReal / ∑' b, (w b).toReal) * (ENNReal.ofReal (-Φ σ)).toReal := fun σ => by
    rw [← mul_sub, Real.toReal_ofReal_sub_toReal_ofReal_neg]
  rw [toReal_tsum_prod_div_eq_tsum w hw _ fun _ => ENNReal.ofReal_ne_top,
    toReal_tsum_prod_div_eq_tsum w hw _ fun _ => ENNReal.ofReal_ne_top, ← Summable.tsum_sub s1 s2]
  simp_rw [e]
  exact ⟨s1.sub s2, trivial⟩

section GibbsSeries

variable {α K : Type*} [Fintype K] {W : α → ℝ}

/-- The Gibbs weights `∏_k W(σ_k) / ∑ W` of `K` replicas sum to one on `K → α`
(`tsum_prod_pi` for the normalized weights).  No sign condition is needed: a nonzero sum forces
summability, and real summable families are absolutely summable. -/
theorem hasSum_prod_div (h0 : ∑' b, W b ≠ 0) :
    HasSum (fun σ : K → α => ∏ k, W (σ k) / ∑' b, W b) 1 := by
  have hs : Summable fun a => W a / ∑' b, W b :=
    (by_contra fun h => h0 (tsum_eq_zero_of_not_summable h) : Summable W).div_const _
  have ht := tsum_prod_pi (J := K) (f := fun _ a => W a / ∑' b, W b) fun _ => hs
  rw [tsum_div_tsum_eq_one_of_ne_zero h0, Finset.prod_const_one] at ht
  exact ht ▸ (summable_prod_pi (J := K) (f := fun _ a => W a / ∑' b, W b) fun _ => hs).hasSum

/-- A bounded observable with values in a Banach space is summable against the Gibbs weights (of
any sign, with nonzero total). -/
theorem summable_prod_div_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h0 : ∑' b, W b ≠ 0) {Φ : (K → α) → E} {M : ℝ} (hΦ : ∀ σ, ‖Φ σ‖ ≤ M) :
    Summable fun σ : K → α => (∏ k, W (σ k) / ∑' b, W b) • Φ σ := by
  refine Summable.of_norm_bounded ((hasSum_prod_div h0).summable.norm.mul_right M) fun σ => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hΦ σ) (norm_nonneg _)

/-- The case `E = ℝ` of `summable_prod_div_smul`. -/
theorem summable_prod_div_mul (h0 : ∑' b, W b ≠ 0) {Φ : (K → α) → ℝ} {M : ℝ}
    (hΦ : ∀ σ, |Φ σ| ≤ M) : Summable fun σ : K → α => (∏ k, W (σ k) / ∑' b, W b) * Φ σ := by
  simpa only [smul_eq_mul] using summable_prod_div_smul (E := ℝ) h0 hΦ

/-- The Gibbs series of a bounded observable is bounded by the same constant
(`abs_tsum_prod_pi_mul_le_bound` for the normalized weights). -/
theorem abs_tsum_prod_div_mul_le (hW : ∀ a, 0 ≤ W a) (h0 : ∑' b, W b ≠ 0)
    {Φ : (K → α) → ℝ} {M : ℝ} (hΦ : ∀ σ, |Φ σ| ≤ M) :
    |∑' σ : K → α, (∏ k, W (σ k) / ∑' b, W b) * Φ σ| ≤ M := by
  have h := abs_tsum_prod_pi_mul_le_bound (J := K) (w := fun a => W a / ∑' b, W b)
    (fun a => div_nonneg (hW a) (tsum_nonneg hW))
    ((by_contra fun h => h0 (tsum_eq_zero_of_not_summable h) : Summable W).div_const _)
    (tsum_div_tsum_eq_one_of_ne_zero h0) hΦ
  simpa only [Finset.prod_div_distrib] using h

/-- **Marginalizing the last replica.** The Gibbs series of an observable of the first `n`
replicas does not change when a further replica is added.  The weights may have any sign. -/
theorem tsum_prod_div_mul_castSucc {n : ℕ}
    (h0 : ∑' b, W b ≠ 0) {Φ : (Fin n → α) → ℝ} {M : ℝ} (hΦ : ∀ σ, |Φ σ| ≤ M) :
    ∑' τ : Fin (n + 1) → α, (∏ k, W (τ k) / ∑' b, W b) * Φ (fun k => τ k.castSucc) =
      ∑' σ : Fin n → α, (∏ k, W (σ k) / ∑' b, W b) * Φ σ := by
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => α).tsum_eq]
  have e : ∀ x : α × (Fin n → α),
      (∏ k, W (Fin.snocEquiv (fun _ : Fin (n + 1) => α) x k) / ∑' b, W b) *
        Φ (fun k => Fin.snocEquiv (fun _ : Fin (n + 1) => α) x k.castSucc) =
      (W x.1 / ∑' b, W b) * ((∏ k, W (x.2 k) / ∑' b, W b) * Φ x.2) := by
    intro x
    rw [Fin.prod_univ_castSucc]
    simp [Fin.snocEquiv, Fin.snoc_castSucc, Fin.snoc_last]
    ring
  simp_rw [e]
  have hg := summable_prod_div_mul (K := Fin n) h0 hΦ
  have hf : Summable fun a => W a / ∑' b, W b :=
    (by_contra fun h => h0 (tsum_eq_zero_of_not_summable h) : Summable W).div_const _
  rw [← tsum_mul_tsum_of_summable_norm (hf.norm) (hg.norm), tsum_div_const, div_self h0,
    one_mul]

/-- A Gibbs series of measurable weights and measurable observables is a measurable function of
the parameter. -/
theorem measurable_tsum_prod_div_mul {X : Type*} [MeasurableSpace X] [Countable α]
    (W : X → α → ℝ) (hW : ∀ a, Measurable fun x => W x a) (Ψ : (K → α) → X → ℝ)
    (hΨ : ∀ τ, Measurable (Ψ τ)) :
    Measurable fun x => ∑' τ : K → α, (∏ k, W x (τ k) / ∑' c, W x c) * Ψ τ x := by
  have hZ : Measurable fun x => ∑' c, W x c := Measurable.tsum hW
  exact Measurable.tsum fun τ => (Finset.measurable_prod _ fun k _ => (hW (τ k)).div hZ).mul
    (hΨ τ)

end GibbsSeries

section RandomWeights

variable {Ω α K E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [Countable α]
  [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {W : Ω → α → ℝ}
  (hW : ∀ a, AEStronglyMeasurable (fun ω => W ω a) P)
  (hgood : ∀ᵐ ω ∂P, (∀ a, 0 ≤ W ω a) ∧ ∑' a, W ω a ≠ 0)

include hW hgood in
/-- **Integrability of a Gibbs average with random weights.** If the weights are almost surely
nonnegative with a nonzero sum, the Gibbs average of a bounded random observable with values in a
Banach space is integrable. -/
theorem integrable_tsum_prod_div_smul {Φ : (K → α) → Ω → E}
    (hΦ : ∀ τ, AEStronglyMeasurable (Φ τ) P) {M : ℝ} (hM : ∀ᵐ ω ∂P, ∀ τ, ‖Φ τ ω‖ ≤ M) :
    Integrable (fun ω => ∑' τ : K → α, (∏ k, W ω (τ k) / ∑' b, W ω b) • Φ τ ω) P := by
  have hZ : AEMeasurable (fun ω => ∑' b, W ω b) P :=
    AEMeasurable.tsum fun a => (hW a).aemeasurable
  refine Integrable.of_bound (AEStronglyMeasurable.tsum fun τ =>
    (Finset.aemeasurable_fun_prod _ fun k _ =>
      (hW (τ k)).aemeasurable.div hZ).aestronglyMeasurable.smul (hΦ τ)) M ?_
  filter_upwards [hgood, hM] with ω h1 h2
  have hs : Summable (W ω) := by_contra fun h => h1.2 (tsum_eq_zero_of_not_summable h)
  exact norm_tsum_prod_pi_smul_le_bound (w := fun a => W ω a / ∑' b, W ω b)
    (fun a => div_nonneg (h1.1 a) (tsum_nonneg h1.1)) (hs.div_const _)
    (tsum_div_tsum_eq_one_of_ne_zero h1.2) h2

include hW hgood in
/-- **The expected Gibbs average with random weights is linear in the observable**, for bounded
random observables with values in a Banach space. -/
theorem integral_tsum_prod_div_smul_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {Φ : ι → (K → α) → Ω → E} (hΦ : ∀ i τ, AEStronglyMeasurable (Φ i τ) P) {M : ι → ℝ}
    (hM : ∀ i, ∀ᵐ ω ∂P, ∀ τ, ‖Φ i τ ω‖ ≤ M i) :
    ∫ ω, ∑' τ : K → α, (∏ k, W ω (τ k) / ∑' b, W ω b) • ∑ i ∈ s, c i • Φ i τ ω ∂P =
      ∑ i ∈ s, c i • ∫ ω, ∑' τ : K → α, (∏ k, W ω (τ k) / ∑' b, W ω b) • Φ i τ ω ∂P := by
  have e : ∀ᵐ ω ∂P, ∑' τ : K → α, (∏ k, W ω (τ k) / ∑' b, W ω b) • ∑ i ∈ s, c i • Φ i τ ω =
      ∑ i ∈ s, c i • ∑' τ : K → α, (∏ k, W ω (τ k) / ∑' b, W ω b) • Φ i τ ω := by
    filter_upwards [hgood, (Finset.eventually_all s).2 fun i _ => hM i] with ω h1 h2
    have hs := fun i hi => summable_prod_div_smul (K := K) h1.2 (h2 i hi)
    rw [← Finset.sum_congr rfl fun i hi => (hs i hi).tsum_const_smul (c i),
      ← Summable.tsum_finsetSum fun i hi => (hs i hi).const_smul (c i)]
    refine tsum_congr fun τ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [integral_congr_ae e]
  exact (integral_finsetSum _ fun i _ =>
    (integrable_tsum_prod_div_smul hW hgood (hΦ i) (hM i)).smul (c i)).trans
    (Finset.sum_congr rfl fun i _ => integral_smul (c i) _)

end RandomWeights

section Cascade

/-- The Gibbs weight `∏_l w_{τ l} exp (t g(τ l)) / ∑_α w_α exp (t g(α))` of a family `τ` of `n`
leaves. -/
local notation "gibbsWeight(" r ", " n ", " σ ", " t ", " u ", " lab "; " τ ")" =>
  ∏ l : Fin n, ENNReal.toReal (cascadeBranchWeight u (τ l)) *
      Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab (τ l) i) /
    ∑' b : Fin r → ℕ, ENNReal.toReal (cascadeBranchWeight u b) *
      Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab b i)

variable (r n : ℕ) (σ : ℕ → ℝ) (t : ℝ) (u : (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ≥0∞)
  (lab : (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ)

/-- The real weights of a cascade with finite branch weights and positive finite total mass are
nonnegative, summable, with a nonzero sum. -/
theorem summable_tsum_ne_zero_cascadeWeight (hu : ∀ α : Fin r → ℕ, cascadeBranchWeight u α ≠ ∞)
    (h0 : ∑' α : Fin r → ℕ, cascadeBranchWeight u α *
      ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab α i)) ≠ 0)
    (ht : ∑' α : Fin r → ℕ, cascadeBranchWeight u α *
      ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab α i)) ≠ ∞) :
    Summable (fun α : Fin r → ℕ => (cascadeBranchWeight u α).toReal *
      Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab α i)) ∧
    ∑' α : Fin r → ℕ, (cascadeBranchWeight u α).toReal *
      Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab α i) ≠ 0 := by
  have e : ∀ α : Fin r → ℕ, (cascadeBranchWeight u α).toReal *
      Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab α i) = (cascadeBranchWeight u α *
      ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab α i))).toReal := fun α => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simp_rw [e]
  refine ⟨ENNReal.summable_toReal ht, ?_⟩
  rw [← ENNReal.tsum_toReal_eq (f := fun α => cascadeBranchWeight u α *
    ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab α i)))
    fun α => ENNReal.mul_ne_top (hu α) ENNReal.ofReal_ne_top]
  exact (ENNReal.toReal_pos h0 ht).ne'

/-- **The Gibbs series of a real function of the overlaps and the labels.** If the Gibbs average of
its absolute value is finite, the series converges absolutely and is the difference of the real
parts of the Gibbs averages of its positive and negative parts. -/
theorem summable_and_tsum_cascadeSeries_eq
    (Ξ : (Fin n → Fin n → Fin (r + 1)) → (Fin n → Fin r → ℝ) → ℝ)
    (hu : ∀ α : Fin r → ℕ, cascadeBranchWeight u α ≠ ∞)
    (ht : ∑' α : Fin r → ℕ, cascadeBranchWeight u α *
      ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab α i)) ≠ ∞)
    (hΞ : replicaGibbs r n σ t (fun P y => ‖Ξ P y‖ₑ) u lab ≠ ∞) :
    Summable (fun τ : Fin n → Fin r → ℕ => gibbsWeight(r, n, σ, t, u, lab; τ) *
      Ξ (fun l l' => prefixOverlap (τ l) (τ l'))
        (fun l i => leafLabel lab (τ l) i)) ∧
    ∑' τ : Fin n → Fin r → ℕ, gibbsWeight(r, n, σ, t, u, lab; τ) *
      Ξ (fun l l' => prefixOverlap (τ l) (τ l'))
        (fun l i => leafLabel lab (τ l) i) =
      (replicaGibbs r n σ t (fun P y => ENNReal.ofReal (Ξ P y)) u lab).toReal -
        (replicaGibbs r n σ t (fun P y => ENNReal.ofReal (-Ξ P y)) u lab).toReal := by
  have h := summable_and_tsum_prod_div_mul_eq (K := Fin n)
    (fun α : Fin r → ℕ => cascadeBranchWeight u α *
      ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab α i)))
    (fun α => ENNReal.mul_ne_top (hu α) ENNReal.ofReal_ne_top)
    (fun τ => Ξ (fun l l' => prefixOverlap (τ l) (τ l'))
        (fun l i => leafLabel lab (τ l) i))
    fun h => hΞ (by
      rw [replicaGibbs_def, h]
      exact ENNReal.top_div_of_ne_top (ENNReal.pow_ne_top ht))
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
  rw [Fintype.card_fin] at h
  exact h

end Cascade

end SpinGlasses
