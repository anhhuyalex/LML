/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.PolyGrowthIsBigO
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedGaussianProduct
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Gaussian Stein integration by parts for confined extended replica Gibbs states

Continuing `Gibbs/ReplicaConfinedGaussianProduct`: the state `(x, ξ)` now also sees a shared
standard Gaussian vector `w : K → ℝ` through the field `A x ⬝ᵥ w + c_A ξ`.

## Main statements

* `MeasureTheory.hasDerivAt_coord_tilted_prod_gaussian`: the derivative in one coordinate `w k`
  of an `R`-replica expectation.
* `MeasureTheory.exists_integrable_and_abs_le_integral_pi_tilted_prod_gaussianReal`,
  `MeasureTheory.integrable_pi_tilted_prod_gaussianReal_of_poly`: polynomial bounds and
  integrability in `w`.
* `MeasureTheory.integrable_and_integrable_integral_pi_tilted_prod_gaussianReal_of_isBigO`: the
  same integrability from one growth relation, for an observable at most linear in `w`.
* `MeasureTheory.stein_pi_tilted_prod_gaussianReal`: joint Gaussian integration by parts in `w`
  and in the replica coordinate `ξ^{i₀}`, for a polynomially growing observable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Set Filter Asymptotics
open scoped NNReal Topology BigOperators

namespace MeasureTheory

section ConfinedExtended

variable {E K R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
/-- Coordinatewise derivative in `w k` of an `R`-replica expectation under
`(μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2))`. -/
theorem hasDerivAt_coord_tilted_prod_gaussian [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R]
    {κ B₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀)
    {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    (A : E → K → ℝ) (hAm : ∀ k, Measurable fun x => A x k)
    {L_A : ℝ} {n_A : ℕ} (hAb : ∀ k x, |A x k| ≤ L_A * (1 + ‖x‖) ^ n_A)
    (c_A : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    {M₀ M₁ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    {f : (R → E) → ℝ} (hf : Measurable f) {C_f : ℝ} {m_f : ℕ}
    (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f)
    (w : K → ℝ) (k : K) :
    let S (w' : K → ℝ) (p : E × ℝ) : ℝ := A p.1 ⬝ᵥ w' + c_A * p.2
    let ν (w' : K → ℝ) : Measure (E × ℝ) :=
      (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ p.1 + u (S w' p))
    let Φ (w' : K → ℝ) (σ : R → E × ℝ) : ℝ :=
      f (fun r => (σ r).1) * ∏ r, ψ r (S w' (σ r))
    let Φ'_k (σ : R → E × ℝ) : ℝ :=
      f (fun r => (σ r).1) * ∑ j : R, A (σ j).1 k * deriv (ψ j) (S w (σ j)) *
        ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r))
    HasDerivAt (fun z => ∫ σ, Φ (update w k z) σ ∂(Measure.pi fun _ : R => ν (update w k z)))
      ((∫ σ, Φ'_k σ ∂(Measure.pi fun _ : R => ν w)) +
        replicaDiff (ν w) (Φ w) (fun p => A p.1 k * deriv u (S w p))) (w k) := by
  intro S ν Φ Φ'_k
  have hν_eq : ∀ w', ν w' = (μ.prod (volume : Measure ℝ)).tilted
      (fun p => E₀ p.1 + u (S w' p) - p.2 ^ 2 / 2) :=
    fun w' => tilted_prod_gaussianReal_zero_one μ _
  simp_rw [hν_eq]
  have hum : Measurable u := hu.continuous.measurable
  have hψm : ∀ r, Measurable (ψ r) := fun r => (hψd r).continuous.measurable
  have hS_der : ∀ (p : E × ℝ) (z : ℝ),
      HasDerivAt (fun q => S (update w k q) p) (A p.1 k) z := fun p z => by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hasDerivAt_pi.1 (hasDerivAt_update w k z) j).const_mul (A p.1 j)
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h
    exact h.add_const (c_A * p.2)
  let Ψ' (z : ℝ) (σ : R → E × ℝ) : ℝ :=
    f (fun r => (σ r).1) * ∑ j : R, A (σ j).1 k * deriv (ψ j) (S (update w k z) (σ j)) *
      ∏ r ∈ Finset.univ.erase j, ψ r (S (update w k z) (σ r))
  -- the observable and its derivative have polynomial growth, uniformly in the coordinate `z`
  have hA : ∀ j : R, (fun q : ℝ × (R → E × ℝ) => A (q.2 j).1 k) =O[⊤]
      fun q => ∏ r, (1 + ‖q.2 r‖) ^ n_A :=
    isBigO_comp_eval_prod_one_add_norm_pow (σ := Prod.snd) (f := fun x => A x k) (hAb k)
      norm_fst_le
  have hf' : (fun q : ℝ × (R → E × ℝ) => f fun r => (q.2 r).1) =O[⊤]
      fun q => ∏ r, (1 + ‖q.2 r‖) ^ m_f :=
    isBigO_comp_injective_prod_one_add_norm_pow hfb norm_fst_le injective_id
  have hΦO : (fun q : ℝ × (R → E × ℝ) => Φ (update w k q.1) q.2) =O[⊤]
      fun q => ∏ r, (1 + ‖q.2 r‖) ^ (m_f + n_A) :=
    hf'.mul_prod_one_add_norm_pow (isBigO_prod_one_add_norm_pow_of_forall_norm_le
      (fun _ => abs_prod_le_one_add_pow hM₀ M₁ _ _) _)
  have hΨO : (fun q : ℝ × (R → E × ℝ) => Ψ' q.1 q.2) =O[⊤]
      fun q => ∏ r, (1 + ‖q.2 r‖) ^ (m_f + n_A) :=
    hf'.mul_prod_one_add_norm_pow (.fun_sum fun j _ => by
      simpa only [mul_assoc] using (hA j).mul_of_forall_norm_le fun q =>
        abs_deriv_mul_prod_erase_le hM₀ hM₁ j fun r => S (update w k q.1) (q.2 r))
  obtain ⟨C, hC⟩ := isBigO_top.1 (hΦO.prod_left hΨO)
  have hC' : ∀ z σ, |Φ (update w k z) σ| ≤ C * ∏ r, (1 + ‖σ r‖) ^ (m_f + n_A) ∧
      |Ψ' z σ| ≤ C * ∏ r, (1 + ‖σ r‖) ^ (m_f + n_A) := fun z σ => by
    have h := hC (z, σ)
    rw [Real.norm_of_nonneg (by positivity)] at h
    exact ⟨(norm_fst_le _).trans h, (norm_snd_le _).trans h⟩
  have he'b : ∀ z, ∀ p : E × ℝ,
      |A p.1 k * deriv u (S (update w k z) p)| ≤ (|L_A| * |D₁|) * (1 + ‖p‖) ^ n_A := fun z p => by
    have h1 : |A p.1 k| ≤ |L_A| * (1 + ‖p‖) ^ n_A :=
      (hAb k p.1).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity)
        (add_le_add_right (norm_fst_le p) 1) _) (by positivity) (abs_nonneg _))
    exact (abs_mul_le_mul_of_abs_le h1 ((hD₁ _).trans (le_abs_self _))).trans_eq (by ring)
  have hmain := hasDerivAt_integral_pi_tilted_of_confining_replicaDiff (t := w k)
    (μ := μ.prod volume) (R := R) (lt_min hκ one_half_pos) (s := univ) univ_mem
    (e := fun z p => E₀ p.1 + u (S (update w k z) p) - p.2 ^ 2 / 2)
    (e' := fun z p => A p.1 k * deriv u (S (update w k z) p))
    (Ψ := fun z => Φ (update w k z)) (Ψ' := Ψ')
    (fun z _ => by dsimp only [S]; fun_prop [dotProduct]) (by dsimp only [S]; fun_prop [dotProduct])
    (fun z _ => prod_gaussian_exponent_confining hκ hB₀ hE₀_conf hu0 _) (fun z _ => he'b z)
    (fun p z _ => ((((hu _).hasDerivAt.comp z (hS_der p z)).const_add (E₀ p.1)).sub_const
      (p.2 ^ 2 / 2)).congr_deriv (mul_comm _ _))
    (fun z _ => by dsimp only [Φ, S]; fun_prop [dotProduct])
    (by dsimp only [Ψ', S]; fun_prop [dotProduct])
    (fun z _ σ => (hC' z σ).1) (fun z _ σ => (hC' z σ).2) fun σ z _ =>
      ((HasDerivAt.fun_finsetProd (u := Finset.univ) fun r _ =>
        (hψd r _).hasDerivAt.comp z (hS_der (σ r) z)).const_mul (f fun r => (σ r).1)).congr_deriv
        (congrArg _ (Finset.sum_congr rfl fun j _ => by
          simp only [smul_eq_mul, comp_apply]; ring))
  simpa only [Ψ', update_eq_self] using hmain

/-- Combining the coordinate derivatives of a product of factors `ψ r (S (σ r))` with the replica
difference of the tilt: the two terms become one sum over the replicas of the derivative of the
tilted factor, minus `|R|` times a fresh-replica integral. Only the integrability of the two
families of terms is needed: no measurability of `g`, `a`, `S`, `u'` or `ψ` is assumed. -/
theorem add_replicaDiff_prod_eq_sum_sub
    {α : Type*} [MeasurableSpace α] [Fintype R] [DecidableEq R]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (g : (R → α) → ℝ) (a S : α → ℝ) (u : ℝ → ℝ) (ψ : R → ℝ → ℝ)
    (h1 : ∀ j : R, Integrable (fun σ : R → α =>
      g σ * (a (σ j) * deriv (ψ j) (S (σ j)) *
        ∏ r ∈ Finset.univ.erase j, ψ r (S (σ r)))) (Measure.pi fun _ : R => ν))
    (h2 : ∀ j : R, Integrable (fun σ : R → α =>
      (g σ * ∏ r, ψ r (S (σ r))) * (a (σ j) * deriv u (S (σ j)))) (Measure.pi fun _ : R => ν)) :
    (∫ σ : R → α, g σ * (∑ j : R, a (σ j) * deriv (ψ j) (S (σ j)) *
          ∏ r ∈ Finset.univ.erase j, ψ r (S (σ r))) ∂(Measure.pi fun _ : R => ν)) +
      replicaDiff ν (fun σ => g σ * ∏ r, ψ r (S (σ r))) (fun p => a p * deriv u (S p)) =
    (∑ j : R, ∫ σ : R → α, g σ * a (σ j) *
        ((deriv (ψ j) (S (σ j)) + ψ j (S (σ j)) * deriv u (S (σ j))) *
          ∏ r ∈ Finset.univ.erase j, ψ r (S (σ r))) ∂(Measure.pi fun _ : R => ν)) -
      (Fintype.card R : ℝ) * ∫ σ : Option R → α,
        g (fun r => σ (some r)) * a (σ none) *
          (∏ r, ψ r (S (σ (some r)))) * deriv u (S (σ none))
        ∂(Measure.pi fun _ : Option R => ν) := by
  have hsum1 : (∫ σ : R → α, g σ * (∑ j : R, a (σ j) * deriv (ψ j) (S (σ j)) *
        ∏ r ∈ Finset.univ.erase j, ψ r (S (σ r))) ∂(Measure.pi fun _ : R => ν)) =
      ∑ j : R, ∫ σ : R → α, g σ * (a (σ j) * deriv (ψ j) (S (σ j)) *
        ∏ r ∈ Finset.univ.erase j, ψ r (S (σ r))) ∂(Measure.pi fun _ : R => ν) := by
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum _ fun j _ => h1 j
  rw [hsum1, replicaDiff_eq]
  have hsome : ∀ j : R,
      (∫ σ : Option R → α,
          (g (fun r => σ (some r)) * ∏ r, ψ r (S (σ (some r)))) *
            (a (σ (some j)) * deriv u (S (σ (some j))))
          ∂(Measure.pi fun _ : Option R => ν)) =
        ∫ σ : R → α,
          (g σ * ∏ r, ψ r (S (σ r))) * (a (σ j) * deriv u (S (σ j)))
          ∂(Measure.pi fun _ : R => ν) := fun j => by
    obtain ⟨G_j, hG_j⟩ : ∃ G_j : (R → α) → ℝ, G_j = fun σ =>
        (g σ * ∏ r, ψ r (S (σ r))) * (a (σ j) * deriv u (S (σ j))) := ⟨_, rfl⟩
    have hinj := integral_pi_comp_injective ν (Option.some_injective R) G_j
      (by rw [hG_j]; exact (h2 j).aestronglyMeasurable)
    simpa only [hG_j] using hinj
  simp_rw [hsome]
  rw [← add_sub_assoc, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_add (h1 j) (h2 j)]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    dsimp only
    rw [← Finset.mul_prod_erase Finset.univ (fun r => ψ r (S (σ r))) (Finset.mem_univ j)]
    ring
  · congr 1
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)

/-- A replica average whose observable grows linearly in `w` and polynomially in the replicas is
bounded polynomially in the disorder and is integrable against the Gaussian law of `w`. -/
theorem exists_integrable_and_abs_le_integral_pi_tilted_prod_gaussianReal
    {ι : Type*} [Fintype K] [Fintype ι] {κ : ℝ} (hκ : 0 < κ) (m : ℕ) :
    ∃ A_m : ℝ, 0 ≤ A_m ∧
      ∀ {B₀ c₀ : ℝ}, 0 ≤ B₀ → 0 ≤ c₀ →
        ∀ {E₀ : E → ℝ}, Measurable E₀ →
        (∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2) → (∀ x, ‖x‖ ≤ 1 → -c₀ ≤ E₀ x) →
        ∀ (A : E → K → ℝ), (∀ k, Measurable fun x => A x k) →
        ∀ {s_A : ℝ}, 0 ≤ s_A → (∀ k x, ‖x‖ ≤ 1 → |A x k| ≤ s_A) →
        ∀ (c_A : ℝ) {u : ℝ → ℝ}, Differentiable ℝ u → (∀ x, u x ≤ 0) →
        ∀ {D₁ : ℝ}, (∀ x, |deriv u x| ≤ D₁) →
        ∀ {G : (K → ℝ) → (ι → E × ℝ) → ℝ},
        Measurable (fun p : (K → ℝ) × (ι → E × ℝ) => G p.1 p.2) →
        ∀ {C₀ C₁ : ℝ}, 0 ≤ C₀ → 0 ≤ C₁ →
        (∀ w σ, |G w σ| ≤ (C₀ + C₁ * ∑ k, |w k|) * ∏ o, (1 + ‖σ o‖) ^ m) →
        let γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
        let ν (w : K → ℝ) :=
          (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2))
        (∀ w, |∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν w)| ≤
          (C₀ + C₁ * ∑ k, |w k|) * A_m ^ Fintype.card ι *
            (1 + B₀ + (c₀ + (|u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_A|)) + 1 / 2)) ^
              (m * Fintype.card ι)) ∧
          Integrable (fun w => ∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν w)) γ_sh := by
  obtain ⟨A_m, hAm0, hAm_le⟩ :=
    exists_integral_one_add_norm_pow_tilted_prod_gaussian_le (K := K) μ hκ m
  refine ⟨A_m, hAm0, fun {B₀ c₀} hB₀ hc₀ {E₀} hE₀m hE₀_conf hE₀_low A hAm {s_A} hs_A hA_low
    c_A {u} hu hu0 {D₁} hD₁ {G} hGm {C₀ C₁} hC₀ hC₁ hGb => ?_⟩
  intro γ_sh ν
  have hum : Measurable u := hu.continuous.measurable
  have hκ' : 0 < min κ (1 / 2) := lt_min hκ (by positivity)
  have hpt : ∀ w, |∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν w)| ≤
      (C₀ + C₁ * ∑ k, |w k|) * A_m ^ Fintype.card ι *
        (1 + B₀ + (c₀ + (|u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_A|)) + 1 / 2)) ^
          (m * Fintype.card ι) := fun w => by
    have hν_eq : ν w = (μ.prod (volume : Measure ℝ)).tilted
        (fun p => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2) - p.2 ^ 2 / 2) :=
      tilted_prod_gaussianReal_zero_one μ _
    have hem : Measurable fun p : E × ℝ => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2) - p.2 ^ 2 / 2 := by
      fun_prop [dotProduct]
    have hconf : ∀ p : E × ℝ, E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2) - p.2 ^ 2 / 2 ≤
        0 + B₀ * ‖p‖ - min κ (1 / 2) * ‖p‖ ^ 2 :=
      prod_gaussian_exponent_confining hκ hB₀ hE₀_conf hu0 _
    have h1 : |∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν w)| ≤
        (C₀ + C₁ * ∑ k, |w k|) * (∫ p, (1 + ‖p‖) ^ m ∂(ν w)) ^ Fintype.card ι := by
      simp_rw [hν_eq]
      exact abs_integral_pi_tilted_le_of_confining (μ := μ.prod volume) hκ' hem hconf (hGb w)
    have h2 := pow_le_pow_left₀ (integral_nonneg fun _ => by positivity)
      (hAm_le E₀ hE₀m B₀ c₀ hB₀ hE₀_conf hE₀_low A hAm s_A hs_A hA_low c_A u D₁ hu hu0 hD₁ w)
      (Fintype.card ι)
    have hCw : 0 ≤ C₀ + C₁ * ∑ k, |w k| := by
      have : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      positivity
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 hCw)).trans_eq ?_
    rw [mul_pow, ← pow_mul]
    ring
  refine ⟨hpt, ?_⟩
  have hIm : Measurable fun w => ∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν w) := by
    have hν_eq : ∀ w, ν w = (μ.prod (volume : Measure ℝ)).tilted
        (fun p => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2) - p.2 ^ 2 / 2) :=
      fun w => tilted_prod_gaussianReal_zero_one μ _
    simp_rw [hν_eq]
    have he_joint : Measurable fun q : (K → ℝ) × (E × ℝ) =>
        E₀ q.2.1 + u (A q.2.1 ⬝ᵥ q.1 + c_A * q.2.2) - q.2.2 ^ 2 / 2 := by fun_prop [dotProduct]
    exact measurable_integral_pi_tilted
      (μ := μ.prod (volume : Measure ℝ)) he_joint hGm
  set P₀ : ℝ := 1 + C₀ + B₀ + c₀ + |u 0| + |D₁| * |c_A| + 1 / 2
  set P₁ : ℝ := C₁ + |D₁| * s_A
  set deg : ℕ := m * Fintype.card ι + 1
  have hdom : Integrable (fun w : K → ℝ => A_m ^ Fintype.card ι *
      (P₀ + P₁ * ∑ k, |w k|) ^ deg) γ_sh :=
    (integrable_const_add_mul_sum_abs_pow_pi_gaussianReal P₀ P₁ deg).const_mul _
  refine hdom.mono' hIm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs]
  refine (hpt w).trans ?_
  have hw0 : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb1 : C₀ + C₁ * ∑ k, |w k| ≤ P₀ + P₁ * ∑ k, |w k| := by
    dsimp only [P₀, P₁]
    nlinarith [abs_nonneg (u 0), mul_nonneg (abs_nonneg D₁) (abs_nonneg c_A),
      mul_nonneg (mul_nonneg (abs_nonneg D₁) hs_A) hw0]
  have hb2 : 1 + B₀ + (c₀ + (|u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_A|)) + 1 / 2) ≤
      P₀ + P₁ * ∑ k, |w k| := by
    dsimp only [P₀, P₁]
    nlinarith [mul_nonneg hC₁ hw0]
  calc (C₀ + C₁ * ∑ k, |w k|) * A_m ^ Fintype.card ι *
          (1 + B₀ + (c₀ + (|u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_A|)) + 1 / 2)) ^
            (m * Fintype.card ι)
      = A_m ^ Fintype.card ι * ((C₀ + C₁ * ∑ k, |w k|) *
          (1 + B₀ + (c₀ + (|u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_A|)) + 1 / 2)) ^
            (m * Fintype.card ι)) := by ring
    _ ≤ A_m ^ Fintype.card ι * ((P₀ + P₁ * ∑ k, |w k|) *
          (P₀ + P₁ * ∑ k, |w k|) ^ (m * Fintype.card ι)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hb1 (pow_le_pow_left₀ (by positivity) hb2 _) (by positivity) (by positivity))
          (pow_nonneg hAm0 _)
    _ = A_m ^ Fintype.card ι * (P₀ + P₁ * ∑ k, |w k|) ^ deg := by
        dsimp only [deg]; rw [pow_succ']

/-- Replica observables of polynomial growth are integrable for the extended Gibbs state. -/
theorem integrable_pi_tilted_prod_gaussianReal_of_poly [Fintype K] {ι : Type*} [Fintype ι]
    {κ B₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀) {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    (A : E → K → ℝ) (hAm : ∀ k, Measurable fun x => A x k)
    (c_A : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    (w : K → ℝ) (G : (ι → E × ℝ) → ℝ) (hGm : Measurable G) {C : ℝ} {m : ℕ}
    (hGb : ∀ σ, |G σ| ≤ C * ∏ o, (1 + ‖σ o‖) ^ m) :
    Integrable G (Measure.pi fun _ : ι =>
      ((μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2)))) := by
  rw [tilted_prod_gaussianReal_zero_one μ]
  have hκ' : 0 < min κ (1 / 2) := lt_min hκ (by positivity)
  have hem : Measurable fun p : E × ℝ => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2) - p.2 ^ 2 / 2 := by
    have := hu.continuous.measurable
    fun_prop [dotProduct]
  exact integrable_pi_tilted_of_confining (μ := μ.prod volume) hκ' hem.aestronglyMeasurable
    (prod_gaussian_exponent_confining hκ hB₀ hE₀_conf hu0 _) hGm.aestronglyMeasurable
    (fun σ => by simpa only [Real.norm_eq_abs] using hGb σ)

/-- **Integrability criterion for replica averages in a Gaussian field.** Let the observable
`G w σ` be jointly measurable and of polynomial growth in the replicas `σ`, and at most linear in
the disorder `w`. Then `G w` is integrable for the replicas of the extended Gibbs state at every
`w`, and its Gibbs average is integrable for the Gaussian law of `w`. -/
theorem integrable_and_integrable_integral_pi_tilted_prod_gaussianReal_of_isBigO
    {ι : Type*} [Fintype K] [Fintype ι] {κ B₀ c₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀)
    {E₀ : E → ℝ} (hE₀m : Measurable E₀) (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    (hE₀_low : ∀ x, ‖x‖ ≤ 1 → -c₀ ≤ E₀ x) {A : E → K → ℝ} (hAm : ∀ k, Measurable fun x => A x k)
    {s_A : ℝ} (hA_low : ∀ k x, ‖x‖ ≤ 1 → |A x k| ≤ s_A) (c_A : ℝ) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0) {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    {G : (K → ℝ) → (ι → E × ℝ) → ℝ}
    (hGm : Measurable fun p : (K → ℝ) × (ι → E × ℝ) => G p.1 p.2) {m : ℕ}
    (hG : (fun p : (K → ℝ) × (ι → E × ℝ) => G p.1 p.2) =O[⊤]
      fun p => (1 + ∑ k, |p.1 k|) * ∏ o, (1 + ‖p.2 o‖) ^ m) :
    (∀ w, Integrable (G w) (Measure.pi fun _ : ι =>
        (μ.prod (gaussianReal 0 1)).tilted fun p => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2))) ∧
      Integrable (fun w => ∫ σ, G w σ ∂(Measure.pi fun _ : ι =>
        (μ.prod (gaussianReal 0 1)).tilted fun p => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2)))
        (Measure.pi fun _ : K => gaussianReal 0 1) := by
  obtain ⟨C, hC⟩ := isBigO_top.1 hG
  have hb : ∀ w σ, |G w σ| ≤ (|C| + |C| * ∑ k, |w k|) * ∏ o, (1 + ‖σ o‖) ^ m := fun w σ => by
    refine (hC (w, σ)).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans_eq
      ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    ring
  refine ⟨fun w => integrable_pi_tilted_prod_gaussianReal_of_poly μ hκ hB₀ hE₀m hE₀_conf A hAm c_A
    hu hu0 w (G w) (hGm.comp measurable_prodMk_left) (hb w), ?_⟩
  obtain ⟨_, -, h⟩ :=
    exists_integrable_and_abs_le_integral_pi_tilted_prod_gaussianReal (K := K) (ι := ι) μ hκ m
  exact (h hB₀ (nonneg_of_confining_of_neg_le hE₀_conf hE₀_low) hE₀m hE₀_conf hE₀_low A hAm
    (abs_nonneg s_A) (fun k x hx => (hA_low k x hx).trans (le_abs_self _)) c_A hu hu0 hD₁ hGm
    (abs_nonneg C) (abs_nonneg C) hb).2

/-- One coordinate of `w` is dominated by `1 + ∑ k, |w k|`. -/
private theorem isBigO_apply_one_add_sum_abs [Fintype K] {α : Type*} (w : α → K → ℝ) (k : K) :
    (fun a => w a k) =O[⊤] fun a => 1 + ∑ k, |w a k| :=
  .of_bound 1 (.of_forall fun a => by
    rw [one_mul, Real.norm_of_nonneg (r := 1 + _) (by positivity), Real.norm_eq_abs]
    exact (Finset.single_le_sum (f := fun k => |w a k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)).trans (le_add_of_nonneg_left zero_le_one))

/-- A bound that does not see `w` stays true after multiplication by `1 + ∑ k, |w k|`. -/
private theorem _root_.Asymptotics.IsBigO.one_add_sum_abs_mul [Fintype K] {α : Type*} {F P : α → ℝ}
    (h : F =O[⊤] P) (w : α → K → ℝ) : F =O[⊤] fun a => (1 + ∑ k, |w a k|) * P a :=
  h.trans (.of_bound 1 (.of_forall fun a => by
    rw [one_mul, norm_mul, Real.norm_of_nonneg (r := 1 + _) (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (by positivity))))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A constant factor comes out of the disorder average of a Gibbs average. -/
private theorem integral_integral_const_mul {W : Type*} [MeasurableSpace W] {γ : Measure W}
    {ρ : W → Measure E} (c : ℝ) (G : W → E → ℝ) :
    ∫ w, ∫ x, c * G w x ∂ρ w ∂γ = c * ∫ w, ∫ x, G w x ∂ρ w ∂γ := by
  simp only [integral_const_mul]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The disorder average of a Gibbs average is additive over a finite sum of observables and one
further observable, when each of them is integrable for the Gibbs measures and has an integrable
Gibbs average. -/
private theorem integral_integral_sum_add {W ι : Type*} [MeasurableSpace W] {γ : Measure W}
    {ρ : W → Measure E} [Fintype ι] {G : ι → W → E → ℝ} {H : W → E → ℝ}
    (hG : ∀ k, (∀ w, Integrable (G k w) (ρ w)) ∧ Integrable (fun w => ∫ x, G k w x ∂ρ w) γ)
    (hH : (∀ w, Integrable (H w) (ρ w)) ∧ Integrable (fun w => ∫ x, H w x ∂ρ w) γ) :
    Integrable (fun w => ∫ x, (∑ k, G k w x) + H w x ∂ρ w) γ ∧
      ∫ w, ∫ x, (∑ k, G k w x) + H w x ∂ρ w ∂γ =
        (∑ k, ∫ w, ∫ x, G k w x ∂ρ w ∂γ) + ∫ w, ∫ x, H w x ∂ρ w ∂γ := by
  have h : ∀ w, ∫ x, (∑ k, G k w x) + H w x ∂ρ w =
      (∑ k, ∫ x, G k w x ∂ρ w) + ∫ x, H w x ∂ρ w := fun w => by
    rw [integral_add (integrable_finsetSum _ fun k _ => (hG k).1 w) (hH.1 w),
      integral_finsetSum _ fun k _ => (hG k).1 w]
  simp_rw [h]
  refine ⟨(integrable_finsetSum _ fun k _ => (hG k).2).add hH.2, ?_⟩
  rw [integral_add (integrable_finsetSum _ fun k _ => (hG k).2) hH.2,
    integral_finsetSum _ fun k _ => (hG k).2]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The field `(w, σ) ↦ A (σ i).1 ⬝ᵥ w + c_A (σ i).2` of replica `i` is jointly measurable. -/
theorem measurable_dotProduct_add_mul_snd_apply {ι : Type*} [Fintype K]
    {A : E → K → ℝ} (hAm : ∀ k, Measurable fun x => A x k) (c_A : ℝ) (i : ι) :
    Measurable fun p : (K → ℝ) × (ι → E × ℝ) => A (p.2 i).1 ⬝ᵥ p.1 + c_A * (p.2 i).2 := by
  fun_prop [dotProduct]

private theorem stein_coord_pi_tilted_prod_gaussianReal [Fintype K]
    [Fintype R] [DecidableEq R]
    {κ B₀ c₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀)
    {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    (hE₀_low : ∀ x, ‖x‖ ≤ 1 → -c₀ ≤ E₀ x)
    (A : E → K → ℝ) (hAm : ∀ k, Measurable fun x => A x k)
    {L_A : ℝ} {n_A : ℕ} (hAb : ∀ k x, |A x k| ≤ L_A * (1 + ‖x‖) ^ n_A)
    (c_A : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    {M₀ M₁ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    {f : (R → E) → ℝ} (hf : Measurable f) {C_f : ℝ} {m_f : ℕ}
    (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f)
    (k : K) :
    let γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
    let S (w : K → ℝ) (p : E × ℝ) : ℝ := A p.1 ⬝ᵥ w + c_A * p.2
    let ν (w : K → ℝ) : Measure (E × ℝ) :=
      (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ p.1 + u (S w p))
    let ψ_d (r : R) (x : ℝ) : ℝ := deriv (ψ r) x + ψ r x * deriv u x
    ∫ w, w k * (∫ σ : R → E × ℝ,
        f (fun r => (σ r).1) * ∏ r, ψ r (S w (σ r)) ∂(Measure.pi fun _ : R => ν w)) ∂γ_sh =
      (∑ j : R, ∫ w, ∫ σ : R → E × ℝ,
          f (fun r => (σ r).1) * A (σ j).1 k *
            (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))
          ∂(Measure.pi fun _ : R => ν w) ∂γ_sh) -
        (Fintype.card R : ℝ) * ∫ w, ∫ σ : Option R → E × ℝ,
          f (fun r => (σ (some r)).1) * A (σ none).1 k *
            (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none))
          ∂(Measure.pi fun _ : Option R => ν w) ∂γ_sh := by
  intro γ_sh S ν ψ_d
  have hum : Measurable u := hu.continuous.measurable
  have hψm : ∀ r, Measurable (ψ r) := fun r => (hψd r).continuous.measurable
  have hA_low (j : K) (x : E) (hx : ‖x‖ ≤ 1) : |A x j| ≤ L_A * 2 ^ n_A :=
    norm_le_mul_two_pow_of_norm_le_one (f := fun x => A x j) (hAb j) hx
  have hψB : ∀ x : R → ℝ, |∏ r, ψ r (x r)| ≤ (1 + |M₀| + |M₁|) ^ Fintype.card R :=
    abs_prod_le_one_add_pow hM₀ M₁ _
  -- the integrability criterion, for `R` replicas and for one fresh replica
  have hR := @integrable_and_integrable_integral_pi_tilted_prod_gaussianReal_of_isBigO
    E K _ _ _ _ _ μ _ R _ _ κ B₀ c₀ hκ hB₀ E₀ hE₀m hE₀_conf hE₀_low A hAm _ hA_low c_A u hu hu0
    D₁ hD₁
  have hO := @integrable_and_integrable_integral_pi_tilted_prod_gaussianReal_of_isBigO
    E K _ _ _ _ _ μ _ (Option R) _ _ κ B₀ c₀ hκ hB₀ E₀ hE₀m hE₀_conf hE₀_low A hAm _ hA_low c_A u
    hu hu0 D₁ hD₁
  have hfR : (fun p : (K → ℝ) × (R → E × ℝ) => f fun r => (p.2 r).1) =O[⊤]
      fun p => ∏ r, (1 + ‖p.2 r‖) ^ m_f :=
    isBigO_comp_injective_prod_one_add_norm_pow hfb norm_fst_le injective_id
  have hAR (j : R) : (fun p : (K → ℝ) × (R → E × ℝ) => A (p.2 j).1 k) =O[⊤]
      fun p => ∏ r, (1 + ‖p.2 r‖) ^ n_A :=
    isBigO_comp_eval_prod_one_add_norm_pow (σ := Prod.snd) (f := fun x => A x k) (hAb k)
      norm_fst_le j
  have hL := hR (G := fun w σ => w k * (f (fun r => (σ r).1) * ∏ r, ψ r (S w (σ r))))
    (by dsimp only [S]; fun_prop [dotProduct])
    ((isBigO_apply_one_add_sum_abs Prod.fst k).mul (hfR.mul_of_forall_norm_le fun _ => hψB _))
  have hT (j : R) := hR (G := fun w σ => f (fun r => (σ r).1) * A (σ j).1 k *
      (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r))))
    (by dsimp only [S, ψ_d]; fun_prop [dotProduct])
    (((hfR.mul_prod_one_add_norm_pow (hAR j)).mul_of_forall_norm_le fun p =>
      abs_tiltedDeriv_mul_prod_erase_le hM₀ hM₁ hD₁ j fun r => S p.1 (p.2 r))
      |>.one_add_sum_abs_mul Prod.fst)
  have hN := hO (G := fun w σ => f (fun r => (σ (some r)).1) * A (σ none).1 k *
      (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none)))
    (by dsimp only [S]; fun_prop [dotProduct])
    ((((isBigO_comp_injective_prod_one_add_norm_pow (σ := Prod.snd) hfb norm_fst_le
      (Option.some_injective R)).mul_prod_one_add_norm_pow
      (isBigO_comp_eval_prod_one_add_norm_pow (f := fun x => A x k) (hAb k) norm_fst_le none)
      |>.mul_of_forall_norm_le fun _ => hψB _).mul_of_forall_norm_le fun _ => hD₁ _)
      |>.one_add_sum_abs_mul Prod.fst)
  have h1 (j : R) := hR (G := fun w σ => f (fun r => (σ r).1) * (A (σ j).1 k *
      deriv (ψ j) (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r))))
    (by dsimp only [S]; fun_prop [dotProduct])
    (by
      simpa only [mul_assoc] using ((hfR.mul_prod_one_add_norm_pow
        (hAR j)).mul_of_forall_norm_le fun p =>
          abs_deriv_mul_prod_erase_le hM₀ hM₁ j fun r => S p.1 (p.2 r))
        |>.one_add_sum_abs_mul Prod.fst)
  have h2 (j : R) := hR (G := fun w σ => (f (fun r => (σ r).1) * ∏ r, ψ r (S w (σ r))) *
      (A (σ j).1 k * deriv u (S w (σ j))))
    (by dsimp only [S]; fun_prop [dotProduct])
    (((hfR.mul_of_forall_norm_le fun _ => hψB _).mul_prod_one_add_norm_pow
      ((hAR j).mul_of_forall_norm_le fun _ => hD₁ _)).one_add_sum_abs_mul Prod.fst)
  classical
  have hderiv (w : K → ℝ) := (hasDerivAt_coord_tilted_prod_gaussian μ hκ hB₀ hE₀m hE₀_conf A hAm hAb
    c_A hu hu0 hD₁ ψ hψd hM₀ hM₁ hf hfb w k).congr_deriv (by
      have : IsProbabilityMeasure (ν w) :=
        isProbabilityMeasure_tilted_prod_gaussianReal_of_confining μ hκ hE₀m hE₀_conf hum hu0
          (S := S w) (by dsimp only [S]; fun_prop [dotProduct])
      exact add_replicaDiff_prod_eq_sum_sub (ν w) (fun σ => f (fun r => (σ r).1))
        (fun p => A p.1 k) (S w) u ψ (fun j => (h1 j).1 w) fun j => (h2 j).1 w)
  have hstein := integral_eval_smul_pi_gaussianReal_eq_of_coord (fun _ : K => (1 : ℝ≥0)) k hderiv
    (by simpa only [smul_eq_mul, integral_const_mul] using hL.2)
    ((integrable_finsetSum _ fun j _ => (hT j).2).sub (hN.2.const_mul _))
  rw [NNReal.coe_one, one_smul] at hstein
  refine hstein.trans ((integral_sub (integrable_finsetSum _ fun j _ => (hT j).2)
    (hN.2.const_mul _)).trans ?_)
  rw [integral_finsetSum _ fun j _ => (hT j).2, integral_const_mul]

/-- **Joint Gaussian integration by parts in `(w, ξ^{i₀})`** for an `R`-replica expectation of a
polynomially growing observable under `(μ.prod (gaussianReal 0 1)).tilted (E₀ + u ∘ S)`. -/
theorem stein_pi_tilted_prod_gaussianReal [Fintype K]
    [Fintype R] [DecidableEq R]
    {κ B₀ c₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀)
    {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    (hE₀_low : ∀ x, ‖x‖ ≤ 1 → -c₀ ≤ E₀ x)
    (A B : E → K → ℝ) (hAm : ∀ k, Measurable fun x => A x k)
    (hBm : ∀ k, Measurable fun x => B x k)
    {L_A L_B : ℝ} {n_A n_B : ℕ}
    (hAb : ∀ k x, |A x k| ≤ L_A * (1 + ‖x‖) ^ n_A)
    (hBb : ∀ k x, |B x k| ≤ L_B * (1 + ‖x‖) ^ n_B)
    (c_A c_B : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    {M₀ M₁ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    {f : (R → E) → ℝ} (hf : Measurable f) {C_f : ℝ} {m_f : ℕ}
    (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f)
    (i₀ : R) :
    let γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
    let S (w : K → ℝ) (p : E × ℝ) : ℝ := A p.1 ⬝ᵥ w + c_A * p.2
    let W (w : K → ℝ) (p : E × ℝ) : ℝ := B p.1 ⬝ᵥ w + c_B * p.2
    let ν (w : K → ℝ) : Measure (E × ℝ) :=
      (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ p.1 + u (S w p))
    let ψ_d (r : R) (x : ℝ) : ℝ := deriv (ψ r) x + ψ r x * deriv u x
    Integrable (fun w => ∫ σ : R → E × ℝ,
        f (fun r => (σ r).1) * W w (σ i₀) * ∏ r, ψ r (S w (σ r))
        ∂(Measure.pi fun _ : R => ν w)) γ_sh ∧
      (∀ j : R, Integrable (fun w => ∫ σ : R → E × ℝ,
          f (fun r => (σ r).1) *
            (B (σ i₀).1 ⬝ᵥ A (σ j).1 + if j = i₀ then c_B * c_A else 0) *
            (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))
          ∂(Measure.pi fun _ : R => ν w)) γ_sh) ∧
      Integrable (fun w => ∫ σ : Option R → E × ℝ,
          f (fun r => (σ (some r)).1) * (B (σ (some i₀)).1 ⬝ᵥ A (σ none).1) *
            (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none))
          ∂(Measure.pi fun _ : Option R => ν w)) γ_sh ∧
      ∫ w, ∫ σ : R → E × ℝ,
          f (fun r => (σ r).1) * W w (σ i₀) * ∏ r, ψ r (S w (σ r))
          ∂(Measure.pi fun _ : R => ν w) ∂γ_sh =
        (∑ j : R, ∫ w, ∫ σ : R → E × ℝ,
            f (fun r => (σ r).1) *
              (B (σ i₀).1 ⬝ᵥ A (σ j).1 + if j = i₀ then c_B * c_A else 0) *
              (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))
            ∂(Measure.pi fun _ : R => ν w) ∂γ_sh) -
          (Fintype.card R : ℝ) * ∫ w, ∫ σ : Option R → E × ℝ,
            f (fun r => (σ (some r)).1) * (B (σ (some i₀)).1 ⬝ᵥ A (σ none).1) *
              (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none))
            ∂(Measure.pi fun _ : Option R => ν w) ∂γ_sh := by
  intro γ_sh S W ν ψ_d
  have hum : Measurable u := hu.continuous.measurable
  have hψm : ∀ r, Measurable (ψ r) := fun r => (hψd r).continuous.measurable
  have hA_low (j : K) (x : E) (hx : ‖x‖ ≤ 1) : |A x j| ≤ L_A * 2 ^ n_A :=
    norm_le_mul_two_pow_of_norm_le_one (f := fun x => A x j) (hAb j) hx
  have hψB : ∀ x : R → ℝ, |∏ r, ψ r (x r)| ≤ (1 + |M₀| + |M₁|) ^ Fintype.card R :=
    abs_prod_le_one_add_pow hM₀ M₁ _
  -- the integrability criterion, for `R` replicas and for one fresh replica
  have hR := @integrable_and_integrable_integral_pi_tilted_prod_gaussianReal_of_isBigO
    E K _ _ _ _ _ μ _ R _ _ κ B₀ c₀ hκ hB₀ E₀ hE₀m hE₀_conf hE₀_low A hAm _ hA_low c_A u hu hu0
    D₁ hD₁
  have hO := @integrable_and_integrable_integral_pi_tilted_prod_gaussianReal_of_isBigO
    E K _ _ _ _ _ μ _ (Option R) _ _ κ B₀ c₀ hκ hB₀ E₀ hE₀m hE₀_conf hE₀_low A hAm _ hA_low c_A u
    hu hu0 D₁ hD₁
  have hfR : (fun p : (K → ℝ) × (R → E × ℝ) => f fun r => (p.2 r).1) =O[⊤]
      fun p => ∏ r, (1 + ‖p.2 r‖) ^ m_f :=
    isBigO_comp_injective_prod_one_add_norm_pow hfb norm_fst_le injective_id
  have hBR (k : K) : (fun p : (K → ℝ) × (R → E × ℝ) => B (p.2 i₀).1 k) =O[⊤]
      fun p => ∏ r, (1 + ‖p.2 r‖) ^ n_B :=
    isBigO_comp_eval_prod_one_add_norm_pow (σ := Prod.snd) (f := fun x => B x k) (hBb k)
      norm_fst_le i₀
  have hψ' (j : R) (p : (K → ℝ) × (R → E × ℝ)) : ‖ψ_d j (S p.1 (p.2 j)) *
      ∏ r ∈ Finset.univ.erase j, ψ r (S p.1 (p.2 r))‖ ≤
        (1 + |D₁|) * (1 + |M₀| + |M₁|) ^ Fintype.card R :=
    abs_tiltedDeriv_mul_prod_erase_le hM₀ hM₁ hD₁ j fun r => S p.1 (p.2 r)
  -- the summands of the three observables
  have hL (k : K) := hR
    (G := fun w σ => w k * (f (fun r => (σ r).1) * B (σ i₀).1 k * ∏ r, ψ r (S w (σ r))))
    (by dsimp only [S]; fun_prop [dotProduct])
    ((isBigO_apply_one_add_sum_abs Prod.fst k).mul ((hfR.mul_prod_one_add_norm_pow
      (hBR k)).mul_of_forall_norm_le fun _ => hψB _))
  have hξ := hR
    (G := fun w σ => c_B * (f (fun r => (σ r).1) * (σ i₀).2 * ∏ r, ψ r (S w (σ r))))
    (by dsimp only [S]; fun_prop [dotProduct])
    ((((hfR.mul_prod_one_add_norm_pow (isBigO_comp_eval_prod_one_add_norm_pow (σ := Prod.snd)
      (f := fun x : ℝ => x) (L := 1) (m := 1) (by simp) norm_snd_le i₀)).mul_of_forall_norm_le
      fun _ => hψB _).const_mul_left c_B).one_add_sum_abs_mul Prod.fst)
  have hT (j : R) (k : K) := hR (G := fun w σ => f (fun r => (σ r).1) * B (σ i₀).1 k *
      A (σ j).1 k * (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r))))
    (by dsimp only [S, ψ_d]; fun_prop [dotProduct])
    ((((hfR.mul_prod_one_add_norm_pow (hBR k)).mul_prod_one_add_norm_pow
      (isBigO_comp_eval_prod_one_add_norm_pow (σ := Prod.snd) (f := fun x => A x k) (hAb k)
        norm_fst_le j)).mul_of_forall_norm_le (hψ' j)).one_add_sum_abs_mul Prod.fst)
  have hJ (j : R) := hR (G := fun w σ => (if j = i₀ then c_B * c_A else 0) *
      (f (fun r => (σ r).1) * (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))))
    (by dsimp only [S, ψ_d]; fun_prop [dotProduct])
    (((hfR.mul_of_forall_norm_le (hψ' j)).const_mul_left _).one_add_sum_abs_mul Prod.fst)
  have hN (k : K) := hO (G := fun w σ => f (fun r => (σ (some r)).1) * B (σ (some i₀)).1 k *
      A (σ none).1 k * (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none)))
    (by dsimp only [S]; fun_prop [dotProduct])
    ((((isBigO_comp_injective_prod_one_add_norm_pow (σ := Prod.snd) hfb norm_fst_le
      (Option.some_injective R)).mul_prod_one_add_norm_pow
      (isBigO_comp_eval_prod_one_add_norm_pow (f := fun x => B x k) (hBb k) norm_fst_le (some i₀))
      |>.mul_prod_one_add_norm_pow
      (isBigO_comp_eval_prod_one_add_norm_pow (f := fun x => A x k) (hAb k) norm_fst_le none)
      |>.mul_of_forall_norm_le fun _ => hψB _).mul_of_forall_norm_le fun _ => hD₁ _)
      |>.one_add_sum_abs_mul Prod.fst)
  -- each observable is the sum of its summands
  have eL := integral_integral_sum_add hL hξ
  have eT (j : R) := integral_integral_sum_add (hT j) (hJ j)
  have eN := integral_integral_sum_add (H := fun _ _ => 0) hN
    ⟨fun _ => integrable_zero _ _ _, by simp⟩
  have sL (w : K → ℝ) (σ : R → E × ℝ) :
      (∑ k, w k * (f (fun r => (σ r).1) * B (σ i₀).1 k * ∏ r, ψ r (S w (σ r)))) +
        c_B * (f (fun r => (σ r).1) * (σ i₀).2 * ∏ r, ψ r (S w (σ r))) =
      f (fun r => (σ r).1) * W w (σ i₀) * ∏ r, ψ r (S w (σ r)) := by
    simp only [W, dotProduct, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    exact congrArg₂ _ (Finset.sum_congr rfl fun _ _ => by ring) (by ring)
  have sT (j : R) (w : K → ℝ) (σ : R → E × ℝ) :
      (∑ k, f (fun r => (σ r).1) * B (σ i₀).1 k * A (σ j).1 k *
        (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))) +
        (if j = i₀ then c_B * c_A else 0) * (f (fun r => (σ r).1) *
          (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))) =
      f (fun r => (σ r).1) * (B (σ i₀).1 ⬝ᵥ A (σ j).1 + if j = i₀ then c_B * c_A else 0) *
        (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r))) := by
    simp only [dotProduct, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    exact congrArg₂ _ (Finset.sum_congr rfl fun _ _ => by ring) (by ring)
  have sN (w : K → ℝ) (σ : Option R → E × ℝ) :
      (∑ k, f (fun r => (σ (some r)).1) * B (σ (some i₀)).1 k * A (σ none).1 k *
        (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none))) + 0 =
      f (fun r => (σ (some r)).1) * (B (σ (some i₀)).1 ⬝ᵥ A (σ none).1) *
        (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none)) := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, add_zero, mul_assoc]
  simp only [sL] at eL
  simp only [sT] at eT
  simp only [sN] at eN
  refine ⟨eL.1, fun j => (eT j).1, eN.1, ?_⟩
  -- integration by parts in each coordinate of `w` and in `(σ i₀).2`
  have hcoord (k : K) := stein_coord_pi_tilted_prod_gaussianReal μ hκ hB₀ hE₀m hE₀_conf hE₀_low A
    hAm hAb c_A hu hu0 hD₁ ψ hψd hM₀ hM₁ (f := fun a => f a * B (a i₀) k)
    (hf.mul ((hBm k).comp (measurable_pi_apply i₀)))
    (fun a => abs_mul_le_mul_prod_one_add_norm_pow (hfb a) (abs_comp_eval_le_prod (hBb k) a i₀)) k
  have hsnd (w : K → ℝ) := integral_snd_pi_tilted_prod_gaussianReal μ hκ hB₀ hE₀m
    (a := fun x => A x ⬝ᵥ w) (by fun_prop [dotProduct]) hE₀_conf c_A hu hu0 hD₁ ψ hψd hM₀ hM₁ hf hfb
    i₀
  have e1 (k : K) := (integral_congr_ae (.of_forall fun w : K → ℝ =>
    integral_const_mul (w k) fun σ : R → E × ℝ => f (fun r => (σ r).1) * B (σ i₀).1 k *
      ∏ r, ψ r (S w (σ r)))).trans (hcoord k)
  have hsnd' (w : K → ℝ) : ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * (σ i₀).2 *
        ∏ r, ψ r (S w (σ r)) ∂(Measure.pi fun _ : R => ν w) =
      c_A * ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * (ψ_d i₀ (S w (σ i₀)) *
        ∏ r ∈ Finset.univ.erase i₀, ψ r (S w (σ r))) ∂(Measure.pi fun _ : R => ν w) :=
    (hsnd w).trans (congrArg _ (integral_congr_ae (.of_forall fun _ => mul_assoc _ _ _)))
  have e2 : ∫ w, ∫ σ : R → E × ℝ, c_B * (f (fun r => (σ r).1) * (σ i₀).2 *
        ∏ r, ψ r (S w (σ r))) ∂(Measure.pi fun _ : R => ν w) ∂γ_sh =
      c_B * c_A * ∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * (ψ_d i₀ (S w (σ i₀)) *
        ∏ r ∈ Finset.univ.erase i₀, ψ r (S w (σ r))) ∂(Measure.pi fun _ : R => ν w) ∂γ_sh := by
    simp_rw [integral_const_mul, hsnd', integral_const_mul, mul_assoc]
  refine eL.2.trans (Eq.trans ?_ (congrArg₂ (· - ·) (Finset.sum_congr rfl fun j _ =>
    (eT j).2.trans (congrArg _ (integral_integral_const_mul _ _))) (congrArg _ eN.2)).symm)
  refine (congrArg₂ _ (Finset.sum_congr rfl fun k _ => e1 k) e2).trans ?_
  simp only [integral_zero, add_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

end ConfinedExtended

end MeasureTheory
