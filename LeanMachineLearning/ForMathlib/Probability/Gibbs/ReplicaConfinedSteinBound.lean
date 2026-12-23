/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPiExp
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FreshReplicas
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedStein

/-!
# A covariance bound for the square-root path of confined Gibbs states

The derivative along `v ↦ √v X + √(1 - v) Y` computed in `Gibbs/ReplicaConfinedStein` is a sum of
six groups of replica averages, each against one covariance
`E[S'(σᵃ) S(σᵇ)] = (X(xᵃ) ⬝ᵥ X(xᵇ) - Y ⬝ᵥ Y - 1_{a = b} c²) / 2`.
Here the derivative is bounded by a constant, which depends only on the number of replicas and on
the bounds of `u'`, `u''` and `ψ`, times the sum of the averages of `|f| |covariance|` over two
fresh replicas. The constant does not depend on the dimension of the configuration space.

## Main statements

* `MeasureTheory.exists_hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_abs_le`
* `MeasureTheory.continuousOn_integral_integral_pi_tilted_prod_gaussianReal_sqrt`
* `MeasureTheory.integrable_prod_pi_tilted_prod_gaussianReal_sqrt`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Set Filter Matrix Asymptotics
open scoped NNReal Topology

namespace MeasureTheory

universe u

variable {E K : Type*} {R : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Joint integrability on `P₀.prod γ_sh`** of the quenched replica average at `v ∈ [0, 1]`, for
Fubini between `P₀` and `γ_sh`. -/
theorem integrable_prod_pi_tilted_prod_gaussianReal_sqrt
    {Ω ι : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [Fintype K] [Fintype ι]
    {κ : ℝ} (hκ : 0 < κ) {B₀ c₀ : Ω → ℝ} (hB₀ : ∀ ω, 0 ≤ B₀ ω)
    (hmom : ∀ deg : ℕ, Integrable (fun ω => (1 + B₀ ω + c₀ ω) ^ deg) P₀)
    {E₀ : Ω → E → ℝ} (hE₀m : Measurable fun p : Ω × E => E₀ p.1 p.2)
    (hE₀_conf : ∀ ω x, E₀ ω x ≤ B₀ ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hE₀_low : ∀ ω x, ‖x‖ ≤ 1 → -c₀ ω ≤ E₀ ω x)
    (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (c_ξ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {G : (K → ℝ) → (ι → E × ℝ) → ℝ}
    (hGm : Measurable fun p : (K → ℝ) × (ι → E × ℝ) => G p.1 p.2)
    {C_G : ℝ} {m : ℕ} (hGb : ∀ w σ, |G w σ| ≤ C_G * ∏ o, (1 + ‖σ o‖) ^ m) :
    let γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
    let S (w : K → ℝ) (p : E × ℝ) : ℝ :=
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * p.2)
    Integrable
      (fun p : Ω × (K → ℝ) => ∫ σ : ι → E × ℝ, G p.2 σ
        ∂(Measure.pi fun _ : ι =>
          (μ.prod (gaussianReal 0 1)).tilted fun q => E₀ p.1 q.1 + u (S p.2 q)))
      (P₀.prod γ_sh) := by
  intro γ_sh S
  obtain ⟨W, -, hWi, hW⟩ := exists_forall_abs_integral_pi_tilted_prod_gaussianReal_sqrt_le
    (ι := ι) μ hκ hB₀ hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ m
  obtain ⟨hm, hb⟩ := hW hv0 hv1 hGm (abs_nonneg C_G) fun w σ =>
    (hGb w σ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  exact (((hmom _).mul_prod hWi).const_mul |C_G|).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le ((hb p.1 p.2).trans_eq (mul_assoc _ _ _)))

/-- **Continuity on `[0, 1]` of the disorder-averaged Gibbs expectation along the square-root
cavity path** (including the endpoints `v = 0` and `v = 1` where `√v` and `√(1 - v)` are continuous
but not differentiable). -/
theorem continuousOn_integral_integral_pi_tilted_prod_gaussianReal_sqrt
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [Fintype K] [Fintype R]
    {κ : ℝ} (hκ : 0 < κ) {B₀ c₀ : Ω → ℝ} (hB₀ : ∀ ω, 0 ≤ B₀ ω)
    (hmom : ∀ deg : ℕ, Integrable (fun ω => (1 + B₀ ω + c₀ ω) ^ deg) P₀)
    {E₀ : Ω → E → ℝ} (hE₀m : Measurable fun p : Ω × E => E₀ p.1 p.2)
    (hE₀_conf : ∀ ω x, E₀ ω x ≤ B₀ ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hE₀_low : ∀ ω x, ‖x‖ ≤ 1 → -c₀ ω ≤ E₀ ω x)
    (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (c_ξ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (ψ : R → ℝ → ℝ) (hψc : ∀ r, Continuous (ψ r)) {M₀ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀)
    {f : (R → E) → ℝ} (hf : Measurable f) {C_f : ℝ} {m_f : ℕ}
    (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f) :
    let γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
    let S (v : ℝ) (w : K → ℝ) (p : E × ℝ) : ℝ :=
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * p.2)
    let ν (v : ℝ) (ω : Ω) (w : K → ℝ) : Measure (E × ℝ) :=
      (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ ω p.1 + u (S v w p))
    ContinuousOn
      (fun v => ∫ ω, ∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * ∏ r, ψ r (S v w (σ r))
        ∂(Measure.pi fun _ : R => ν v ω w) ∂γ_sh ∂P₀)
      (Icc 0 1) := by
  intro γ_sh S ν
  have hψm : ∀ r, Measurable (ψ r) := fun r => (hψc r).measurable
  have hum : Measurable u := hu.continuous.measurable
  have hP₀ : IsFiniteMeasure P₀ := (integrable_const_iff_isFiniteMeasure one_ne_zero).1
    (by simpa only [pow_zero] using hmom 0 : Integrable (fun _ => (1 : ℝ)) P₀)
  have hG (v : ℝ) (w : K → ℝ) (σ : R → E × ℝ) : |f (fun r => (σ r).1) * ∏ r, ψ r (S v w (σ r))| ≤
      |C_f| * |M₀| ^ Fintype.card R * ∏ r, (1 + ‖σ r‖) ^ m_f :=
    (abs_mul_le_mul_of_abs_le (abs_comp_le_prod_of_injective hfb norm_fst_le injective_id σ)
      (Finset.univ.abs_prod_le_pow_card fun r _ => (hM₀ r _).trans (le_abs_self _))).trans_eq
      (mul_right_comm _ _ _)
  have hGm (v : ℝ) : Measurable fun p : (K → ℝ) × (R → E × ℝ) =>
      f (fun r => (p.2 r).1) * ∏ r, ψ r (S v p.1 (p.2 r)) := by
    dsimp only [S]; fun_prop [dotProduct]
  obtain ⟨W, -, hWi, hW⟩ := exists_forall_abs_integral_pi_tilted_prod_gaussianReal_sqrt_le
    (ι := R) μ hκ hB₀ hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ m_f
  have hI (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) := hW hv.1 hv.2 (hGm v) (by positivity) (hG v)
  -- the two averages over the disorder are one integral for the product measure
  refine ContinuousOn.congr (f := fun v => ∫ p : Ω × (K → ℝ), ∫ σ : R → E × ℝ,
    f (fun r => (σ r).1) * ∏ r, ψ r (S v p.2 (σ r)) ∂(Measure.pi fun _ : R => ν v p.1 p.2)
      ∂(P₀.prod γ_sh)) ?_ fun v hv => (integral_prod _
    (integrable_prod_pi_tilted_prod_gaussianReal_sqrt μ P₀ hκ hB₀ hmom hE₀m hE₀_conf hE₀_low X Y
      hXm hXb c_ξ hu hu0 hD₁ hv.1 hv.2 (hGm v) (hG v))).symm
  refine continuousOn_of_dominated (fun v hv => (hI v hv).1.aestronglyMeasurable)
    (fun v hv => ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le ((hI v hv).2 p.1 p.2))
    ((((hmom _).mul_prod hWi).const_mul _).congr (ae_of_all _ fun p => (mul_assoc _ _ _).symm))
    (ae_of_all _ fun p => ?_)
  -- at fixed disorder, this is the continuity of a replica average under a confined energy
  have hE : Measurable (E₀ p.1) := hE₀m.of_uncurry_left
  simp only [ν, tilted_prod_gaussianReal_zero_one]
  exact continuousOn_integral_pi_tilted_of_confining (μ := μ.prod volume) (lt_min hκ one_half_pos)
    (fun v _ => by dsimp only [S]; fun_prop [dotProduct])
    (fun v _ => prod_gaussian_exponent_confining hκ (hB₀ p.1) (hE₀_conf p.1) hu0 _)
    (fun x => (by have := hu.continuous; dsimp only [S]; fun_prop : Continuous _).continuousOn)
    (fun v _ => ((hGm v).comp measurable_prodMk_left).aestronglyMeasurable) (fun v _ => hG v p.2)
    fun σ => (by dsimp only [S]; fun_prop : Continuous _).continuousOn

/-- **A quenched average at `v ∈ [0, 1]` is bounded through an observable of more replicas.** If
`|G w|`, read on the replicas `e i` of a larger system, is at most `c H`, then the quenched average
of `G` is at most `c` times the quenched average of `H`. -/
private theorem abs_integral_integral_pi_tilted_prod_gaussianReal_sqrt_le_of_injective
    {Ω ι ι' : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [Fintype K] [Fintype ι] [Fintype ι']
    {κ : ℝ} (hκ : 0 < κ) {B₀ c₀ : Ω → ℝ} (hB₀ : ∀ ω, 0 ≤ B₀ ω)
    (hmom : ∀ deg : ℕ, Integrable (fun ω => (1 + B₀ ω + c₀ ω) ^ deg) P₀)
    {E₀ : Ω → E → ℝ} (hE₀m : Measurable fun p : Ω × E => E₀ p.1 p.2)
    (hE₀_conf : ∀ ω x, E₀ ω x ≤ B₀ ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hE₀_low : ∀ ω x, ‖x‖ ≤ 1 → -c₀ ω ≤ E₀ ω x)
    (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (c_ξ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {e : ι → ι'} (he : Injective e) {G : (K → ℝ) → (ι → E × ℝ) → ℝ} (hGm : ∀ w, Measurable (G w))
    {H : (ι' → E × ℝ) → ℝ} (hHm : Measurable H) {C : ℝ} {m : ℕ}
    (hHb : ∀ σ, |H σ| ≤ C * ∏ o, (1 + ‖σ o‖) ^ m) {c : ℝ}
    (hGH : ∀ w σ, |G w fun i => σ (e i)| ≤ c * H σ) :
    let γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
    let S (w : K → ℝ) (p : E × ℝ) : ℝ :=
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * p.2)
    let ν (ω : Ω) (w : K → ℝ) : Measure (E × ℝ) :=
      (μ.prod (gaussianReal 0 1)).tilted fun p => E₀ ω p.1 + u (S w p)
    |∫ ω, ∫ w, ∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν ω w) ∂γ_sh ∂P₀| ≤
      c * ∫ ω, ∫ w, ∫ σ, H σ ∂(Measure.pi fun _ : ι' => ν ω w) ∂γ_sh ∂P₀ := by
  intro γ_sh S ν
  have hP₀ : IsFiniteMeasure P₀ := (integrable_const_iff_isFiniteMeasure one_ne_zero).1
    (by simpa only [pow_zero] using hmom 0 : Integrable (fun _ => (1 : ℝ)) P₀)
  have hum : Measurable u := hu.continuous.measurable
  have hi := integrable_prod_pi_tilted_prod_gaussianReal_sqrt μ P₀ hκ hB₀ hmom hE₀m hE₀_conf
    hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ hv0 hv1 (G := fun _ => H) (hHm.comp measurable_snd)
    fun _ => hHb
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.integral_prod_left.const_mul _)
    (hi.prod_right_ae.mono fun ω hω => ?_)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hω.const_mul _) (ae_of_all _ fun w => ?_)
  have hE : Measurable (E₀ ω) := hE₀m.of_uncurry_left
  have hSm : Measurable (S w) := by dsimp only [S]; fun_prop [dotProduct]
  have hprob : IsProbabilityMeasure (ν ω w) :=
    isProbabilityMeasure_tilted_prod_gaussianReal_of_confining μ hκ hE (hE₀_conf ω) hum hu0 hSm
  have hHi : Integrable H (Measure.pi fun _ : ι' => ν ω w) := by
    simp only [ν, tilted_prod_gaussianReal_zero_one]
    exact integrable_pi_tilted_of_confining (μ := μ.prod volume) (lt_min hκ one_half_pos)
      (by fun_prop) (prod_gaussian_exponent_confining hκ (hB₀ ω) (hE₀_conf ω) hu0 _)
      hHm.aestronglyMeasurable hHb
  rw [← integral_pi_comp_injective (ν ω w) he (G w) (hGm w).aestronglyMeasurable,
    ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hHi.const_mul _) (ae_of_all _ (hGH w))

/-- The six covariance groups are bounded separately: their coefficients are at most
`(n + 1) ^ 2`. -/
private theorem abs_half_mul_covariance_groups_le {n p a b c d e g a' b' c' d' e' g' : ℝ}
    (hn : 0 ≤ n) (ha : |a| ≤ p * a') (hb : |b| ≤ p * b') (hc : |c| ≤ p * c') (hd : |d| ≤ p * d')
    (he : |e| ≤ p * e') (hg : |g| ≤ p * g') :
    |1 / 2 * (a + b - n * c - n * d - n * e + n * (n + 1) * g)| ≤
      (n + 1) ^ 2 * p * (a' + b' + c' + d' + e' + g') := by
  have h {q x x' : ℝ} (hq : 0 ≤ q) (hqn : q ≤ (n + 1) ^ 2) (hx : |x| ≤ p * x') :
      |q * x| ≤ (n + 1) ^ 2 * (p * x') :=
    abs_mul_le_mul_of_abs_le ((abs_of_nonneg hq).trans_le hqn) hx
  have h1 : 1 ≤ (n + 1) ^ 2 := one_le_pow₀ (le_add_of_nonneg_left hn)
  have hn1 : n ≤ (n + 1) ^ 2 := by linarith only [sq_nonneg n, hn]
  have ha := h zero_le_one h1 ha
  have hb := h zero_le_one h1 hb
  have hc := h hn hn1 hc
  have hd := h hn hn1 hd
  have he := h hn hn1 he
  have hg := h (q := n * (n + 1)) (by positivity) (by linarith only [hn]) hg
  rw [one_mul] at ha hb
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans ?_
  linarith only [ha, hb, hc, hd, he, hg, abs_add_le (a + b - n * c - n * d - n * e)
    (n * (n + 1) * g), abs_sub (a + b - n * c - n * d) (n * e), abs_sub (a + b - n * c) (n * d),
    abs_sub (a + b) (n * c), abs_add_le a b]

/-- The pairs of replicas in the six covariance groups are different pairs of replicas. -/
private theorem sum_covariance_groups_le [Fintype R] [DecidableEq R]
    {T : Option (Option R) → Option (Option R) → ℝ} (hT : ∀ a b, 0 ≤ T a b) :
    (∑ i : R, T (some (some i)) (some (some i))) +
      (∑ i : R, ∑ j ∈ Finset.univ.erase i, T (some (some i)) (some (some j))) +
      (∑ i : R, T (some (some i)) none) + T none none + (∑ j : R, T none (some (some j))) +
      T none (some none) ≤ ∑ a, ∑ b, T a b := by
  have h1 := Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset R)) =>
    hT (some (some i)) (some none)
  have h2 := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => hT (some none) b
  rw [← Finset.sum_add_distrib]
  simp only [fun i => Finset.add_sum_erase Finset.univ (fun j => T (some (some i)) (some (some j)))
    (Finset.mem_univ i), Fintype.sum_option, Finset.sum_add_distrib] at h2 ⊢
  linarith only [h1, h2]

/-- **Covariance bound for the derivative along the square-root path** (the model-free form of
Talagrand's Eq. (3.96)). Under the hypotheses of
`hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt`, the quenched average of
`f(x) ∏_r ψ_r(S_v(σʳ))` has a derivative at `v₀ ∈ (0, 1)` whose absolute value is at most
`(n + 1)² B ^ (n + 2)` times `∑_{a, b} ν(|f| |X(xᵃ) ⬝ᵥ X(xᵇ) - Y ⬝ᵥ Y - 1_{a = b} c²|)`, where
`n = |R|`, the replicas `a, b` run over `R` and two fresh ones, and
`B = 1 + |M₀| + |M₁| + |M₂| + |D₁| + |D₂|`. -/
theorem exists_hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_abs_le
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    [Fintype K] [Fintype R] [DecidableEq R]
    {κ : ℝ} (hκ : 0 < κ)
    {B₀ c₀ : Ω → ℝ} (hB₀ : ∀ ω, 0 ≤ B₀ ω)
    (hmom : ∀ deg : ℕ, Integrable (fun ω => (1 + B₀ ω + c₀ ω) ^ deg) P₀)
    {E₀ : Ω → E → ℝ} (hE₀m : Measurable fun p : Ω × E => E₀ p.1 p.2)
    (hE₀_conf : ∀ ω x, E₀ ω x ≤ B₀ ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hE₀_low : ∀ ω x, ‖x‖ ≤ 1 → -c₀ ω ≤ E₀ ω x)
    (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (horth : ∀ x, X x ⬝ᵥ Y = 0)
    (c_ξ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u))
    (hu0 : ∀ x, u x ≤ 0) {D₁ D₂ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    (hψ₂d : ∀ r, Differentiable ℝ (deriv (ψ r)))
    {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀)
    (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂)
    {f : (R → E) → ℝ} (hf : Measurable f) {C_f : ℝ} {m_f : ℕ}
    (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f)
    {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
    let γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
    let S (v : ℝ) (w : K → ℝ) (p : E × ℝ) : ℝ :=
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * p.2)
    let ν (v : ℝ) (ω : Ω) (w : K → ℝ) : Measure (E × ℝ) :=
      (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ ω p.1 + u (S v w p))
    let T (a b : Option (Option R)) : ℝ :=
      ∫ ω, ∫ w, ∫ σ : Option (Option R) → E × ℝ,
        |f (fun r => (σ (some (some r))).1)| *
          |X (σ a).1 ⬝ᵥ X (σ b).1 - (Y ⬝ᵥ Y + if a = b then c_ξ ^ 2 else 0)|
        ∂(Measure.pi fun _ : Option (Option R) => ν v₀ ω w) ∂γ_sh ∂P₀
    ∃ D : ℝ, HasDerivAt
        (fun v => ∫ ω, ∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * ∏ r, ψ r (S v w (σ r))
          ∂(Measure.pi fun _ : R => ν v ω w) ∂γ_sh ∂P₀) D v₀ ∧
      |D| ≤ ((Fintype.card R : ℝ) + 1) ^ 2 *
        (1 + |M₀| + |M₁| + |M₂| + |D₁| + |D₂|) ^ (Fintype.card R + 2) * ∑ a, ∑ b, T a b := by
  intro γ_sh S ν T
  obtain ⟨-, -, -, -, -, -, hd⟩ :=
    hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt μ P₀ hκ hB₀ hmom hE₀m
      hE₀_conf hE₀_low X Y hXm hXb horth c_ξ hu hu₂ hu0 hD₁ hD₂ ψ hψd hψ₂d hM₀ hM₁ hM₂ hf hfb hv₀
  refine ⟨_, hd, ?_⟩
  have hψm r : Measurable (ψ r) := (hψd r).continuous.measurable
  obtain ⟨hB1, hψ0, -, hu1, -, hψ1, hψ2, hW⟩ := abs_tiltedDeriv_le_pow hM₀ hM₁ hM₂ hD₁ hD₂
  set B : ℝ := 1 + |M₀| + |M₁| + |M₂| + |D₁| + |D₂|
  set n : ℕ := Fintype.card R with hn
  -- the covariance observable of a pair of replicas has polynomial growth
  let H (a b : Option (Option R)) (σ : Option (Option R) → E × ℝ) : ℝ :=
    |f (fun r => (σ (some (some r))).1)| *
      |X (σ a).1 ⬝ᵥ X (σ b).1 - (Y ⬝ᵥ Y + if a = b then c_ξ ^ 2 else 0)|
  have hHm (a b : Option (Option R)) : Measurable (H a b) := by
    simp only [H, ← Real.norm_eq_abs]
    fun_prop [dotProduct]
  have hss : Injective fun r : R => some (some r) :=
    (Option.some_injective _).comp (Option.some_injective R)
  have hHb (a b : Option (Option R)) : ∃ C, ∀ σ, |H a b σ| ≤
      C * ∏ o, (1 + ‖σ o‖) ^ (m_f + (n_X + n_X)) := by
    have hX (o : Option (Option R)) (k : K) := isBigO_comp_eval_prod_one_add_norm_pow (l := ⊤)
      (σ := fun σ : Option (Option R) → E × ℝ => σ) (f := fun x => X x k) (hXb k) norm_fst_le o
    have hf' : (fun σ : Option (Option R) → E × ℝ => f fun r => (σ (some (some r))).1) =O[⊤]
        fun σ => ∏ o, (1 + ‖σ o‖) ^ m_f :=
      isBigO_comp_injective_prod_one_add_norm_pow (σ := fun σ => σ) hfb norm_fst_le hss
    obtain ⟨C, hC⟩ := isBigO_top.1 (hf'.norm_left.mul_prod_one_add_norm_pow
      ((IsBigO.fun_sum (s := Finset.univ) fun k _ => (hX a k).mul_prod_one_add_norm_pow
        (hX b k)).sub (isBigO_prod_one_add_norm_pow_of_forall_norm_le (fun _ =>
          le_refl ‖Y ⬝ᵥ Y + if a = b then c_ξ ^ 2 else 0‖) _)).norm_left)
    exact ⟨C, fun σ => (hC σ).trans_eq (by rw [Real.norm_of_nonneg (by positivity)])⟩
  -- every group is controlled by one of the pair averages
  have key {ι : Type u} [Fintype ι] (e : ι → Option (Option R)) (he : Injective e)
      (a b : Option (Option R)) (G : (K → ℝ) → (ι → E × ℝ) → ℝ) (hGm : ∀ w, Measurable (G w))
      (hGb : ∀ w σ, |G w (fun i => σ (e i))| ≤ B ^ (n + 2) * H a b σ) :
      |∫ ω, ∫ w, ∫ σ : ι → E × ℝ, G w σ ∂(Measure.pi fun _ : ι => ν v₀ ω w) ∂γ_sh ∂P₀| ≤
        B ^ (n + 2) * T a b :=
    abs_integral_integral_pi_tilted_prod_gaussianReal_sqrt_le_of_injective μ P₀ hκ hB₀ hmom hE₀m
      hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ hv₀.1.le hv₀.2.le he hGm (hHm a b)
      (hHb a b).choose_spec hGb
  have hprod (s : Finset R) (x : R → ℝ) : |∏ r ∈ s, ψ r (x r)| ≤ B ^ s.card :=
    s.abs_prod_le_pow_card fun r _ => hψ0 r _
  have hu1 (x : ℝ) : |deriv u x| ≤ B ^ 1 := (hu1 x).trans_eq (pow_one B).symm
  have hmul {x y : ℝ} {a b : ℕ} (hx : |x| ≤ B ^ a) (hy : |y| ≤ B ^ b) : |x * y| ≤ B ^ (a + b) :=
    (abs_mul_le_mul_of_abs_le hx hy).trans_eq (pow_add _ _ _).symm
  have hfin {F C P : ℝ} {k : ℕ} (hP : |P| ≤ B ^ k) (hk : k ≤ n + 2) :
      |F * C * P| ≤ B ^ (n + 2) * (|F| * |C|) := by
    rw [abs_mul, abs_mul, mul_comm (B ^ (n + 2))]
    exact mul_le_mul_of_nonneg_left (hP.trans (pow_le_pow_right₀ hB1 hk)) (by positivity)
  have hcard (i : R) : (Finset.univ.erase i).card + 1 = n :=
    Finset.card_erase_add_one (Finset.mem_univ i)
  have hos : Injective (Option.map (some : R → Option R)) :=
    Option.map_injective (Option.some_injective R)
  -- collect the six groups
  have hT a b : 0 ≤ T a b := by positivity
  have hsum {ι : Type u} (s : Finset ι) (x t : ι → ℝ) (h : ∀ i ∈ s, |x i| ≤ B ^ (n + 2) * t i) :
      |∑ i ∈ s, x i| ≤ B ^ (n + 2) * ∑ i ∈ s, t i := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)
  have hne₁ (i : R) : (some (some i) : Option (Option R)) ≠ none := Option.some_ne_none _
  have hne₂ : (none : Option (Option R)) ≠ some none := (Option.some_ne_none _).symm
  refine (abs_half_mul_covariance_groups_le n.cast_nonneg (hsum _ _ _ fun i _ => key _ hss
    (some (some i)) (some (some i)) _ (fun w => by dsimp only [S]; fun_prop [dotProduct])
      fun w σ => ?_) (hsum _ _ _ fun i _ => hsum _ _ _ fun j hj => key _ hss (some (some i))
    (some (some j)) _ (fun w => by dsimp only [S]; fun_prop [dotProduct]) fun w σ => ?_)
    (hsum _ _ _ fun i _ => key _ hos (some (some i)) none _
      (fun w => by dsimp only [S]; fun_prop [dotProduct]) fun w σ => ?_)
    (key _ hos none none _ (fun w => by dsimp only [S]; fun_prop [dotProduct]) fun w σ => ?_)
    (hsum _ _ _ fun j _ => key _ hos none (some (some j)) _
      (fun w => by dsimp only [S]; fun_prop [dotProduct]) fun w σ => ?_)
    (key id injective_id none (some none) _ (fun w => by dsimp only [S]; fun_prop [dotProduct])
      fun w σ => ?_)).trans (mul_le_mul_of_nonneg_left (sum_covariance_groups_le hT)
        (by positivity))
  · simp only [H, reduceIte]
    exact hfin (hmul (hψ2 i _) (hprod _ _)) (by have := hcard i; omega)
  · have hne : (some (some i) : Option (Option R)) ≠ some (some j) := fun h =>
      Finset.ne_of_mem_erase hj (hss h).symm
    simp only [H, hne, reduceIte, add_zero]
    exact hfin (hmul (hmul (hψ1 i _) (hψ1 j _)) (hprod _ _))
      (by have := hcard i; have := Finset.card_erase_add_one hj; omega)
  · simp only [H, hne₁, reduceIte, add_zero, Option.map_some, Option.map_none]
    rw [mul_assoc _ _ (deriv u _)]
    exact hfin (hmul (hmul (hψ1 i _) (hprod _ _)) (hu1 _)) (by have := hcard i; omega)
  · simp only [H, reduceIte, Option.map_some, Option.map_none]
    rw [mul_assoc _ _ (deriv (deriv u) _ + _)]
    exact hfin (hmul (hprod _ _) (hW _)) (by rw [hn, Finset.card_univ])
  · simp only [H, (hne₁ j).symm, reduceIte, add_zero, Option.map_some, Option.map_none]
    rw [mul_assoc _ _ (deriv u _)]
    exact hfin (hmul (hmul (hψ1 j _) (hprod _ _)) (hu1 _)) (by have := hcard j; omega)
  · simp only [H, hne₂, reduceIte, add_zero, id_eq]
    rw [mul_assoc _ (deriv u _), mul_assoc _ _ (deriv u _ * _)]
    exact hfin (hmul (hprod _ _) (hmul (hu1 _) (hu1 _))) (by rw [hn, Finset.card_univ])

end MeasureTheory
