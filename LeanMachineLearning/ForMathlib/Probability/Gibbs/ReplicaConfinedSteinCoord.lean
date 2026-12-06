/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedGaussianProduct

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
* `MeasureTheory.stein_pi_tilted_prod_gaussianReal`: joint Gaussian integration by parts in `w`
  and in the replica coordinate `ξ^{i₀}`, for a polynomially growing observable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Set Filter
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
  have hdu : Measurable (deriv u) := measurable_deriv u
  have hSm : ∀ w', Measurable (S w') := fun w' => by
    have hdot : Measurable fun p : E × ℝ => A p.1 ⬝ᵥ w' :=
      Finset.measurable_sum _ fun j _ => ((hAm j).comp measurable_fst).mul_const (w' j)
    exact hdot.add (measurable_snd.const_mul c_A)
  have hem : ∀ z, Measurable (fun p : E × ℝ => E₀ p.1 + u (S (update w k z) p) - p.2 ^ 2 / 2) :=
    fun z => ((hE₀m.comp measurable_fst).add (hum.comp (hSm _))).sub
      ((measurable_snd.pow_const 2).div_const 2)
  have hκ' : 0 < min κ (1 / 2) := lt_min hκ (by positivity)
  have hconf : ∀ z, ∀ p : E × ℝ,
      E₀ p.1 + u (S (update w k z) p) - p.2 ^ 2 / 2 ≤
        0 + B₀ * ‖p‖ - min κ (1 / 2) * ‖p‖ ^ 2 :=
    fun z => prod_gaussian_exponent_confining hκ hB₀ hE₀_conf hu0 _
  have hS_der : ∀ (p : E × ℝ) (z : ℝ),
      HasDerivAt (fun q => S (update w k q) p) (A p.1 k) z := fun p z => by
    have h1 : ∀ j : K, HasDerivAt (fun q => A p.1 j * update w k q j)
        (if j = k then A p.1 k else 0) z := fun j => by
      by_cases hjk : j = k
      · subst hjk
        simpa [update_self] using ((hasDerivAt_id z).const_mul (A p.1 j))
      · have hup : ∀ q, update w k q j = w j := fun q => update_of_ne hjk q w
        simpa [hjk, hup] using hasDerivAt_const z (A p.1 j * w j)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h1 j
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    exact hsum.add_const (c_A * p.2)
  have hed : ∀ (p : E × ℝ) (z : ℝ),
      HasDerivAt (fun q => E₀ p.1 + u (S (update w k q) p) - p.2 ^ 2 / 2)
        (A p.1 k * deriv u (S (update w k z) p)) z := fun p z =>
    ((((hu _).hasDerivAt.comp z (hS_der p z)).const_add (E₀ p.1)).sub_const
      (p.2 ^ 2 / 2)).congr_deriv (mul_comm _ _)
  have he'm : Measurable (fun p : E × ℝ => A p.1 k * deriv u (S (update w k (w k)) p)) := by
    rw [update_eq_self]
    exact ((hAm k).comp measurable_fst).mul (hdu.comp (hSm w))
  have he'b : ∀ z, ∀ p : E × ℝ,
      |A p.1 k * deriv u (S (update w k z) p)| ≤ (|L_A| * |D₁|) * (1 + ‖p‖) ^ n_A := fun z p => by
    rw [abs_mul]
    have h1 : |A p.1 k| ≤ |L_A| * (1 + ‖p‖) ^ n_A :=
      (hAb k p.1).trans (mul_le_mul (le_abs_self _)
        (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le p) 1) _)
        (by positivity) (abs_nonneg _))
    exact (mul_le_mul h1 ((hD₁ _).trans (le_abs_self _)) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  set Ψ' : ℝ → (R → E × ℝ) → ℝ := fun z σ =>
    f (fun r => (σ r).1) * ∑ j : R, A (σ j).1 k * deriv (ψ j) (S (update w k z) (σ j)) *
      ∏ r ∈ Finset.univ.erase j, ψ r (S (update w k z) (σ r))
  have hΦm : ∀ z, Measurable (Φ (update w k z)) := fun z =>
    (hf.comp (measurable_pi_iff.2 fun r => measurable_fst.comp (measurable_pi_apply r))).mul
      (Finset.measurable_prod _ fun r _ =>
        (hψd r).continuous.measurable.comp ((hSm _).comp (measurable_pi_apply r)))
  have hΦ'm : Measurable (Ψ' (w k)) := by
    dsimp only [Ψ']
    rw [update_eq_self]
    exact (hf.comp (measurable_pi_iff.2 fun r => measurable_fst.comp (measurable_pi_apply r))).mul
      (Finset.measurable_sum _ fun j _ =>
        ((((hAm k).comp (measurable_fst.comp (measurable_pi_apply j))).mul
          ((measurable_deriv (ψ j)).comp ((hSm w).comp (measurable_pi_apply j)))).mul
          (Finset.measurable_prod _ fun r _ =>
            (hψd r).continuous.measurable.comp ((hSm w).comp (measurable_pi_apply r)))))
  set C_ψ : ℝ := (1 + |M₀| + |M₁|) ^ Fintype.card R
  have hfb_p : ∀ σ : R → E × ℝ, |f (fun r => (σ r).1)| ≤ |C_f| * ∏ r, (1 + ‖σ r‖) ^ m_f :=
    abs_comp_le_prod_of_injective hfb norm_fst_le Function.injective_id
  have hΦb : ∀ z, ∀ σ : R → E × ℝ,
      |Φ (update w k z) σ| ≤ (|C_f| * C_ψ * (1 + |L_A| * Fintype.card R)) *
        ∏ r, (1 + ‖σ r‖) ^ (m_f + n_A) := fun z σ => by
    rw [abs_mul]
    have h1 : |∏ r, ψ r (S (update w k z) (σ r))| ≤ C_ψ :=
      abs_prod_le_one_add_pow hM₀ M₁ _ fun r => S (update w k z) (σ r)
    have h2 : ∏ r, (1 + ‖σ r‖) ^ m_f ≤ ∏ r, (1 + ‖σ r‖) ^ (m_f + n_A) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun r _ =>
        pow_le_pow_right₀ (by linarith [norm_nonneg (σ r)]) (Nat.le_add_right _ _)
    refine (mul_le_mul (hfb_p σ) h1 (abs_nonneg _) (by positivity)).trans ?_
    calc |C_f| * (∏ r, (1 + ‖σ r‖) ^ m_f) * C_ψ
        ≤ |C_f| * C_ψ * 1 * ∏ r, (1 + ‖σ r‖) ^ (m_f + n_A) := by
          have := mul_le_mul_of_nonneg_left h2
            (mul_nonneg (abs_nonneg C_f) (by positivity : 0 ≤ C_ψ))
          linarith
      _ ≤ (|C_f| * C_ψ * (1 + |L_A| * Fintype.card R)) * ∏ r, (1 + ‖σ r‖) ^ (m_f + n_A) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
            (Finset.prod_nonneg fun _ _ => by positivity)
  have hΦ'b : ∀ z, ∀ σ : R → E × ℝ,
      |Ψ' z σ| ≤ (|C_f| * C_ψ * (1 + |L_A| * Fintype.card R)) *
        ∏ r, (1 + ‖σ r‖) ^ (m_f + n_A) := by
    intro z σ
    have hsum_le : |∑ j : R, A (σ j).1 k * deriv (ψ j) (S (update w k z) (σ j)) *
        ∏ r ∈ Finset.univ.erase j, ψ r (S (update w k z) (σ r))| ≤
        (C_ψ * (|L_A| * Fintype.card R)) * ∏ r, (1 + ‖σ r‖) ^ n_A := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j : R, |A (σ j).1 k * deriv (ψ j) (S (update w k z) (σ j)) *
          ∏ r ∈ Finset.univ.erase j, ψ r (S (update w k z) (σ r))| ≤
          (|L_A| * C_ψ) * ∏ r, (1 + ‖σ r‖) ^ n_A := fun j => by
        rw [abs_mul, abs_mul]
        have hx : |A (σ j).1 k| ≤ |L_A| * ∏ r, (1 + ‖σ r‖) ^ n_A := by
          have h0 : |A (σ j).1 k| ≤ |L_A| * (1 + ‖σ j‖) ^ n_A :=
            (hAb k (σ j).1).trans (mul_le_mul (le_abs_self _)
              (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le (σ j)) 1) _)
              (by positivity) (abs_nonneg _))
          exact h0.trans (mul_le_mul_of_nonneg_left (one_add_norm_pow_le_prod σ n_A j)
            (abs_nonneg _))
        have hpr : |deriv (ψ j) (S (update w k z) (σ j))| *
            |∏ r ∈ Finset.univ.erase j, ψ r (S (update w k z) (σ r))| ≤ C_ψ :=
          (abs_mul _ _).symm.trans_le
            (abs_deriv_mul_prod_erase_le hM₀ hM₁ j fun r => S (update w k z) (σ r))
        calc |A (σ j).1 k| * |deriv (ψ j) (S (update w k z) (σ j))| *
              |∏ r ∈ Finset.univ.erase j, ψ r (S (update w k z) (σ r))|
            = |A (σ j).1 k| * (|deriv (ψ j) (S (update w k z) (σ j))| *
                |∏ r ∈ Finset.univ.erase j, ψ r (S (update w k z) (σ r))|) := by ring
          _ ≤ (|L_A| * ∏ r, (1 + ‖σ r‖) ^ n_A) * C_ψ :=
                mul_le_mul hx hpr (by positivity) (by positivity)
          _ = (|L_A| * C_ψ) * ∏ r, (1 + ‖σ r‖) ^ n_A := by ring
      refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact le_of_eq (by ring)
    refine (abs_mul_le_mul_prod_one_add_norm_pow (hfb_p σ) hsum_le).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => by positivity)
    have : 0 ≤ |C_f| * C_ψ := by positivity
    nlinarith
  have hΦd : ∀ (σ : R → E × ℝ) (z : ℝ),
      HasDerivAt (fun q => Φ (update w k q) σ) (Ψ' z σ) z := fun σ z => by
    have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun r q => ψ r (S (update w k q) (σ r))) fun r _ =>
        ((hψd r _).hasDerivAt.comp z (hS_der (σ r) z))
    refine (hprod.const_mul (f (fun r => (σ r).1))).congr_deriv ?_
    dsimp only [Ψ', smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hmain := hasDerivAt_integral_pi_tilted_of_confining_replicaDiff
    (E := E × ℝ) (μ := μ.prod volume) (R := R) hκ' (s := univ) univ_mem
    (e := fun z p => E₀ p.1 + u (S (update w k z) p) - p.2 ^ 2 / 2)
    (e' := fun z p => A p.1 k * deriv u (S (update w k z) p))
    (Ψ := fun z => Φ (update w k z))
    (Ψ' := Ψ')
    (A := 0) (B := B₀) (L := |L_A| * |D₁|) (n := n_A)
    (C := |C_f| * C_ψ * (1 + |L_A| * Fintype.card R)) (m := m_f + n_A)
    (fun z _ => hem z) he'm
    (fun z _ => hconf z) (fun z _ => he'b z) (fun p z _ => hed p z)
    (fun z _ => hΦm z) hΦ'm
    (fun z _ => hΦb z) (fun z _ => hΦ'b z) (fun σ z _ => hΦd σ z)
  simpa only [Ψ', update_eq_self] using hmain

/-- Combining the coordinate derivatives of a product of factors `ψ r (S (σ r))` with the replica
difference of the tilt: the two terms become one sum over the replicas of the derivative of the
tilted factor, minus `|R|` times a fresh-replica integral. -/
theorem add_replicaDiff_prod_eq_sum_sub
    {α : Type*} [MeasurableSpace α] [Fintype R] [DecidableEq R]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (g : (R → α) → ℝ) (hg : Measurable g)
    (a S : α → ℝ) (ha : Measurable a) (hS : Measurable S)
    (u : ℝ → ℝ) (hdu : Measurable (deriv u))
    (ψ : R → ℝ → ℝ) (hψ : ∀ r, Measurable (ψ r))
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
    have hm : Measurable G_j := by
      rw [hG_j]
      exact (hg.mul (Finset.measurable_prod _ fun r _ =>
        (hψ r).comp (hS.comp (measurable_pi_apply r)))).mul
        ((ha.comp (measurable_pi_apply j)).mul (hdu.comp (hS.comp (measurable_pi_apply j))))
    have hinj := integral_pi_comp_injective ν (Option.some_injective R) G_j hm.aestronglyMeasurable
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
    have hSm : Measurable fun p : E × ℝ => A p.1 ⬝ᵥ w + c_A * p.2 :=
      (Finset.measurable_sum _ fun j _ => ((hAm j).comp measurable_fst).mul_const (w j)).add
        (measurable_snd.const_mul c_A)
    have hem : Measurable fun p : E × ℝ => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2) - p.2 ^ 2 / 2 :=
      ((hE₀m.comp measurable_fst).add (hum.comp hSm)).sub
        ((measurable_snd.pow_const 2).div_const 2)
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
        E₀ q.2.1 + u (A q.2.1 ⬝ᵥ q.1 + c_A * q.2.2) - q.2.2 ^ 2 / 2 := by
      have hdot : Measurable fun q : (K → ℝ) × (E × ℝ) => A q.2.1 ⬝ᵥ q.1 :=
        Finset.measurable_sum _ fun k _ =>
          ((hAm k).comp (measurable_fst.comp measurable_snd)).mul
            ((measurable_pi_apply k).comp measurable_fst)
      exact ((hE₀m.comp (measurable_fst.comp measurable_snd)).add
        (hum.comp (hdot.add ((measurable_snd.comp measurable_snd).const_mul c_A)))).sub
        (((measurable_snd.comp measurable_snd).pow_const 2).div_const 2)
    exact measurable_integral_pi_tilted
      (μ := μ.prod (volume : Measure ℝ)) he_joint hGm
  set P₀ : ℝ := 1 + C₀ + B₀ + c₀ + |u 0| + |D₁| * |c_A| + 1 / 2
  set P₁ : ℝ := C₁ + |D₁| * s_A
  have hP₀ : 1 ≤ P₀ := by
    dsimp only [P₀]
    linarith [abs_nonneg (u 0), mul_nonneg (abs_nonneg D₁) (abs_nonneg c_A)]
  have hP₁ : 0 ≤ P₁ := by positivity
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

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The field `(w, σ) ↦ A (σ i).1 ⬝ᵥ w + c_A (σ i).2` of replica `i` is jointly measurable. -/
theorem measurable_dotProduct_add_mul_snd_apply {ι : Type*} [Fintype K]
    {A : E → K → ℝ} (hAm : ∀ k, Measurable fun x => A x k) (c_A : ℝ) (i : ι) :
    Measurable fun p : (K → ℝ) × (ι → E × ℝ) => A (p.2 i).1 ⬝ᵥ p.1 + c_A * (p.2 i).2 := by
  have hdot : Measurable fun p : (K → ℝ) × (ι → E × ℝ) => A (p.2 i).1 ⬝ᵥ p.1 :=
    Finset.measurable_sum _ fun j _ =>
      ((hAm j).comp (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))).mul
        ((measurable_pi_apply j).comp measurable_fst)
  exact hdot.add ((measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)).const_mul c_A)

private theorem stein_coord_pi_tilted_prod_gaussianReal [Fintype K]
    [Fintype R] [DecidableEq R]
    {κ B₀ c₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀) (hc₀ : 0 ≤ c₀)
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
    Integrable (fun w => w k * ∫ σ : R → E × ℝ,
        f (fun r => (σ r).1) * ∏ r, ψ r (S w (σ r)) ∂(Measure.pi fun _ : R => ν w)) γ_sh ∧
      (∀ j : R, Integrable (fun w => ∫ σ : R → E × ℝ,
          f (fun r => (σ r).1) * A (σ j).1 k *
            (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))
          ∂(Measure.pi fun _ : R => ν w)) γ_sh) ∧
      Integrable (fun w => ∫ σ : Option R → E × ℝ,
          f (fun r => (σ (some r)).1) * A (σ none).1 k *
            (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none))
          ∂(Measure.pi fun _ : Option R => ν w)) γ_sh ∧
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
  set s_A : ℝ := |L_A| * 2 ^ n_A
  have hs_A : 0 ≤ s_A := by positivity
  have hA_low : ∀ j x, ‖x‖ ≤ 1 → |A x j| ≤ s_A := fun j x hx =>
    (hAb j x).trans (mul_le_mul (le_abs_self _)
      (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x‖ ≤ 2) _)
      (by positivity) (abs_nonneg _))
  set C_ψ : ℝ := (1 + |M₀| + |M₁|) ^ Fintype.card R
  have hfb_p : ∀ σ : R → E × ℝ, |f (fun r => (σ r).1)| ≤ |C_f| * ∏ r, (1 + ‖σ r‖) ^ m_f :=
    abs_comp_le_prod_of_injective hfb norm_fst_le Function.injective_id
  obtain ⟨_, -, hI1⟩ :=
    exists_integrable_and_abs_le_integral_pi_tilted_prod_gaussianReal (K := K) (ι := R) μ hκ m_f
  have hLHS_i : Integrable (fun w => w k * ∫ σ : R → E × ℝ,
      f (fun r => (σ r).1) * ∏ r, ψ r (S w (σ r)) ∂(Measure.pi fun _ : R => ν w)) γ_sh := by
    have heq : (fun w : K → ℝ => w k * ∫ σ : R → E × ℝ,
        f (fun r => (σ r).1) * ∏ r, ψ r (S w (σ r)) ∂(Measure.pi fun _ : R => ν w)) =
      fun w => ∫ σ : R → E × ℝ, w k * (f (fun r => (σ r).1) * ∏ r, ψ r (S w (σ r)))
        ∂(Measure.pi fun _ : R => ν w) := funext fun _ => (integral_const_mul _ _).symm
    rw [heq]
    refine (hI1 hB₀ hc₀ hE₀m hE₀_conf hE₀_low A hAm hs_A hA_low c_A hu hu0 hD₁
      (G := fun w σ => w k * (f (fun r => (σ r).1) * ∏ r, ψ r (S w (σ r))))
      (((measurable_pi_apply k).comp measurable_fst).mul
        ((hf.comp (measurable_pi_iff.2 fun r =>
          measurable_fst.comp ((measurable_pi_apply r).comp measurable_snd))).mul
          (Finset.measurable_prod _ fun r _ =>
            (hψd r).continuous.measurable.comp
              (measurable_dotProduct_add_mul_snd_apply (ι := R) hAm c_A r))))
      (C₀ := 0) (C₁ := |C_f| * C_ψ) le_rfl (by positivity) fun w σ => ?_).2
    rw [zero_add, abs_mul, abs_mul]
    have hwk : |w k| ≤ ∑ j, |w j| :=
      Finset.single_le_sum (f := fun j => |w j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have hpr : |∏ r, ψ r (S w (σ r))| ≤ C_ψ :=
      abs_prod_le_one_add_pow hM₀ M₁ _ fun r => S w (σ r)
    calc |w k| * (|f (fun r => (σ r).1)| * |∏ r, ψ r (S w (σ r))|)
        ≤ (∑ j, |w j|) * ((|C_f| * ∏ r, (1 + ‖σ r‖) ^ m_f) * C_ψ) :=
          mul_le_mul hwk (mul_le_mul (hfb_p σ) hpr (abs_nonneg _) (by positivity))
            (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ = (|C_f| * C_ψ * ∑ j, |w j|) * ∏ o, (1 + ‖σ o‖) ^ m_f := by ring
  obtain ⟨_, -, hI2⟩ :=
    exists_integrable_and_abs_le_integral_pi_tilted_prod_gaussianReal
      (K := K) (ι := R) μ hκ (m_f + n_A)
  have hRHS1_i : ∀ j : R, Integrable (fun w => ∫ σ : R → E × ℝ,
      f (fun r => (σ r).1) * A (σ j).1 k *
        (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))
      ∂(Measure.pi fun _ : R => ν w)) γ_sh := fun j => by
    have hj_m := measurable_dotProduct_add_mul_snd_apply (ι := R) hAm c_A j
    refine (hI2 hB₀ hc₀ hE₀m hE₀_conf hE₀_low A hAm hs_A hA_low c_A hu hu0 hD₁
      (G := fun w σ => f (fun r => (σ r).1) * A (σ j).1 k *
        (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r))))
      (((hf.comp (measurable_pi_iff.2 fun r =>
        measurable_fst.comp ((measurable_pi_apply r).comp measurable_snd))).mul
        ((hAm k).comp (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)))).mul
        ((((measurable_deriv (ψ j)).comp hj_m).add
          (((hψd j).continuous.measurable.comp hj_m).mul
            ((measurable_deriv u).comp hj_m))).mul
          (Finset.measurable_prod _ fun r _ =>
            (hψd r).continuous.measurable.comp
              (measurable_dotProduct_add_mul_snd_apply (ι := R) hAm c_A r))))
      (C₀ := |C_f| * (|L_A| * ((1 + |D₁|) * C_ψ))) (C₁ := 0) (by positivity) le_rfl
      fun w σ => ?_).2
    rw [zero_mul, add_zero, mul_assoc]
    have hAj : |A (σ j).1 k * (ψ_d j (S w (σ j)) *
        ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))| ≤
        (|L_A| * ((1 + |D₁|) * C_ψ)) * ∏ r, (1 + ‖σ r‖) ^ n_A := by
      rw [abs_mul]
      have hx : |A (σ j).1 k| ≤ |L_A| * ∏ r, (1 + ‖σ r‖) ^ n_A :=
        ((hAb k (σ j).1).trans (mul_le_mul (le_abs_self _)
          (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le (σ j)) 1) _)
          (by positivity) (abs_nonneg _))).trans
          (mul_le_mul_of_nonneg_left (one_add_norm_pow_le_prod σ n_A j) (abs_nonneg _))
      exact (mul_le_mul hx (abs_tiltedDeriv_mul_prod_erase_le hM₀ hM₁ hD₁ j
        fun r => S w (σ r)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact abs_mul_le_mul_prod_one_add_norm_pow (hfb_p σ) hAj
  obtain ⟨_, -, hI3⟩ :=
    exists_integrable_and_abs_le_integral_pi_tilted_prod_gaussianReal
      (K := K) (ι := Option R) μ hκ (m_f + n_A)
  have hRHS2_i : Integrable (fun w => ∫ σ : Option R → E × ℝ,
      f (fun r => (σ (some r)).1) * A (σ none).1 k *
        (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none))
      ∂(Measure.pi fun _ : Option R => ν w)) γ_sh := by
    refine (hI3 hB₀ hc₀ hE₀m hE₀_conf hE₀_low A hAm hs_A hA_low c_A hu hu0 hD₁
      (G := fun w σ => f (fun r => (σ (some r)).1) * A (σ none).1 k *
        (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none)))
      ((((hf.comp (measurable_pi_iff.2 fun r =>
        measurable_fst.comp ((measurable_pi_apply (some r)).comp measurable_snd))).mul
        ((hAm k).comp (measurable_fst.comp ((measurable_pi_apply none).comp measurable_snd)))).mul
        (Finset.measurable_prod _ fun r _ =>
          (hψd r).continuous.measurable.comp
            (measurable_dotProduct_add_mul_snd_apply (ι := Option R) hAm c_A (some r)))).mul
        ((measurable_deriv u).comp
          (measurable_dotProduct_add_mul_snd_apply (ι := Option R) hAm c_A none)))
      (C₀ := |C_f| * (|L_A| * (C_ψ * |D₁|))) (C₁ := 0) (by positivity) le_rfl
      fun w σ => ?_).2
    rw [zero_mul, add_zero, mul_assoc, mul_assoc]
    have hf_opt : |f (fun r => (σ (some r)).1)| ≤ |C_f| * ∏ o, (1 + ‖σ o‖) ^ m_f :=
      abs_comp_some_le_prod hfb_p σ
    have hAn : |A (σ none).1 k * ((∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none)))| ≤
        (|L_A| * (C_ψ * |D₁|)) * ∏ o, (1 + ‖σ o‖) ^ n_A := by
      rw [abs_mul, abs_mul]
      have hx : |A (σ none).1 k| ≤ |L_A| * ∏ o, (1 + ‖σ o‖) ^ n_A :=
        ((hAb k (σ none).1).trans (mul_le_mul (le_abs_self _)
          (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le (σ none)) 1) _)
          (by positivity) (abs_nonneg _))).trans
          (mul_le_mul_of_nonneg_left (one_add_norm_pow_le_prod σ n_A none) (abs_nonneg _))
      have hpu : |∏ r, ψ r (S w (σ (some r)))| * |deriv u (S w (σ none))| ≤ C_ψ * |D₁| :=
        mul_le_mul (abs_prod_le_one_add_pow hM₀ M₁ _ fun r => S w (σ (some r)))
          ((hD₁ _).trans (le_abs_self _)) (abs_nonneg _) (by positivity)
      exact (mul_le_mul hx hpu (by positivity) (by positivity)).trans_eq (by ring)
    exact abs_mul_le_mul_prod_one_add_norm_pow hf_opt hAn
  refine ⟨hLHS_i, hRHS1_i, hRHS2_i, ?_⟩
  classical
  set G_fn : (K → ℝ) → ℝ := fun w =>
    ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * ∏ r, ψ r (S w (σ r)) ∂(Measure.pi fun _ : R => ν w)
  set G'_fn : (K → ℝ) → ℝ := fun w =>
    (∑ j : R, ∫ σ : R → E × ℝ,
        f (fun r => (σ r).1) * A (σ j).1 k *
          (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))
        ∂(Measure.pi fun _ : R => ν w)) -
      (Fintype.card R : ℝ) * ∫ σ : Option R → E × ℝ,
        f (fun r => (σ (some r)).1) * A (σ none).1 k *
          (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none))
        ∂(Measure.pi fun _ : Option R => ν w)
  have hG_der : ∀ w : K → ℝ, HasDerivAt (fun z => G_fn (update w k z)) (G'_fn w) (w k) := by
    intro w
    refine (hasDerivAt_coord_tilted_prod_gaussian μ hκ hB₀ hE₀m hE₀_conf A hAm hAb c_A
      hu hu0 hD₁ ψ hψd hM₀ hM₁ hf hfb w k).congr_deriv ?_
    have hν_eq : ν w = (μ.prod (volume : Measure ℝ)).tilted
        (fun p => E₀ p.1 + u (S w p) - p.2 ^ 2 / 2) :=
      tilted_prod_gaussianReal_zero_one μ _
    have hκ' : 0 < min κ (1 / 2) := lt_min hκ (by positivity)
    have hSm : Measurable (S w) :=
      (Finset.measurable_sum _ fun j _ => ((hAm j).comp measurable_fst).mul_const (w j)).add
        (measurable_snd.const_mul c_A)
    have hem : Measurable fun p : E × ℝ => E₀ p.1 + u (S w p) - p.2 ^ 2 / 2 :=
      ((hE₀m.comp measurable_fst).add (hu.continuous.measurable.comp hSm)).sub
        ((measurable_snd.pow_const 2).div_const 2)
    have hconf : ∀ p : E × ℝ, E₀ p.1 + u (S w p) - p.2 ^ 2 / 2 ≤
        0 + B₀ * ‖p‖ - min κ (1 / 2) * ‖p‖ ^ 2 :=
      prod_gaussian_exponent_confining hκ hB₀ hE₀_conf hu0 _
    have : IsProbabilityMeasure (ν w) := by
      rw [hν_eq]; exact isProbabilityMeasure_tilted
        (integrable_exp_of_confining (μ := μ.prod volume) hκ' hem.aestronglyMeasurable hconf)
    have h1 : ∀ j : R, Integrable (fun σ : R → E × ℝ =>
        f (fun r => (σ r).1) * (A (σ j).1 k * deriv (ψ j) (S w (σ j)) *
          ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))) (Measure.pi fun _ : R => ν w) := fun j => by
      rw [hν_eq]
      refine integrable_pi_tilted_of_confining (μ := μ.prod volume) hκ' hem.aestronglyMeasurable hconf
        ((hf.comp (measurable_pi_iff.2 fun r => measurable_fst.comp (measurable_pi_apply r))).mul
          ((((hAm k).comp (measurable_fst.comp (measurable_pi_apply j))).mul
            ((measurable_deriv (ψ j)).comp (hSm.comp (measurable_pi_apply j)))).mul
            (Finset.measurable_prod _ fun r _ =>
              (hψd r).continuous.measurable.comp
                (hSm.comp (measurable_pi_apply r))))).aestronglyMeasurable
        (C := |C_f| * (|L_A| * C_ψ)) (m := m_f + n_A) fun σ => ?_
      rw [Real.norm_eq_abs]
      have hx : |A (σ j).1 k| ≤ |L_A| * ∏ r, (1 + ‖σ r‖) ^ n_A :=
        ((hAb k (σ j).1).trans (mul_le_mul (le_abs_self _)
          (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le (σ j)) 1) _)
          (by positivity) (abs_nonneg _))).trans
          (mul_le_mul_of_nonneg_left (one_add_norm_pow_le_prod σ n_A j) (abs_nonneg _))
      have hpr : |deriv (ψ j) (S w (σ j)) *
          ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r))| ≤ C_ψ :=
        abs_deriv_mul_prod_erase_le hM₀ hM₁ j fun r => S w (σ r)
      have h2' : |A (σ j).1 k * deriv (ψ j) (S w (σ j)) *
          ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r))| ≤
          (|L_A| * C_ψ) * ∏ r, (1 + ‖σ r‖) ^ n_A := by
        rw [mul_assoc, abs_mul]
        exact (mul_le_mul hx hpr (abs_nonneg _) (by positivity)).trans_eq (by ring)
      exact abs_mul_le_mul_prod_one_add_norm_pow (hfb_p σ) h2'
    have h2 : ∀ j : R, Integrable (fun σ : R → E × ℝ =>
        (f (fun r => (σ r).1) * ∏ r, ψ r (S w (σ r))) *
          (A (σ j).1 k * deriv u (S w (σ j)))) (Measure.pi fun _ : R => ν w) := fun j => by
      rw [hν_eq]
      refine integrable_pi_tilted_of_confining (μ := μ.prod volume) hκ' hem.aestronglyMeasurable hconf
        (((hf.comp (measurable_pi_iff.2 fun r => measurable_fst.comp (measurable_pi_apply r))).mul
          (Finset.measurable_prod _ fun r _ =>
            (hψd r).continuous.measurable.comp (hSm.comp (measurable_pi_apply r)))).mul
          (((hAm k).comp (measurable_fst.comp (measurable_pi_apply j))).mul
            ((measurable_deriv u).comp (hSm.comp (measurable_pi_apply j))))).aestronglyMeasurable
        (C := (|C_f| * C_ψ) * (|L_A| * |D₁|)) (m := m_f + n_A) fun σ => ?_
      rw [Real.norm_eq_abs]
      have hp1 : |f (fun r => (σ r).1) * ∏ r, ψ r (S w (σ r))| ≤
          (|C_f| * C_ψ) * ∏ r, (1 + ‖σ r‖) ^ m_f := by
        rw [abs_mul]
        have hpr : |∏ r, ψ r (S w (σ r))| ≤ C_ψ :=
          abs_prod_le_one_add_pow hM₀ M₁ _ fun r => S w (σ r)
        exact (mul_le_mul (hfb_p σ) hpr (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hp2 : |A (σ j).1 k * deriv u (S w (σ j))| ≤
          (|L_A| * |D₁|) * ∏ r, (1 + ‖σ r‖) ^ n_A := by
        rw [abs_mul]
        have hx : |A (σ j).1 k| ≤ |L_A| * ∏ r, (1 + ‖σ r‖) ^ n_A :=
          ((hAb k (σ j).1).trans (mul_le_mul (le_abs_self _)
            (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le (σ j)) 1) _)
            (by positivity) (abs_nonneg _))).trans
            (mul_le_mul_of_nonneg_left (one_add_norm_pow_le_prod σ n_A j) (abs_nonneg _))
        exact (mul_le_mul hx ((hD₁ _).trans (le_abs_self _)) (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      exact abs_mul_le_mul_prod_one_add_norm_pow hp1 hp2
    exact add_replicaDiff_prod_eq_sum_sub (ν w) (fun σ => f (fun r => (σ r).1))
      (hf.comp (measurable_pi_iff.2 fun r => measurable_fst.comp (measurable_pi_apply r)))
      (fun p => A p.1 k) (S w) ((hAm k).comp measurable_fst) hSm u (measurable_deriv u)
      ψ (fun r => (hψd r).continuous.measurable) h1 h2
  have hG'_int : Integrable G'_fn γ_sh :=
    (integrable_finsetSum _ fun j _ => hRHS1_i j).sub (hRHS2_i.const_mul _)
  have hstein := integral_eval_mul_pi_gaussianReal_eq_of_coord (fun _ : K => (1 : ℝ≥0)) k
    hG_der hLHS_i hG'_int
  rw [NNReal.coe_one, one_mul] at hstein
  refine hstein.trans ?_
  dsimp only [G'_fn]
  rw [integral_sub (integrable_finsetSum _ fun j _ => hRHS1_i j) (hRHS2_i.const_mul _),
    integral_finsetSum _ fun j _ => hRHS1_i j, integral_const_mul]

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
  have hSm : Measurable fun p : E × ℝ => A p.1 ⬝ᵥ w + c_A * p.2 :=
    (Finset.measurable_sum _ fun j _ => ((hAm j).comp measurable_fst).mul_const (w j)).add
      (measurable_snd.const_mul c_A)
  have hem : Measurable fun p : E × ℝ => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2) - p.2 ^ 2 / 2 :=
    ((hE₀m.comp measurable_fst).add (hu.continuous.measurable.comp hSm)).sub
      ((measurable_snd.pow_const 2).div_const 2)
  exact integrable_pi_tilted_of_confining (μ := μ.prod volume) hκ' hem.aestronglyMeasurable
    (prod_gaussian_exponent_confining hκ hB₀ hE₀_conf hu0 _) hGm.aestronglyMeasurable
    (fun σ => by simpa only [Real.norm_eq_abs] using hGb σ)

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
  have hc₀ : 0 ≤ c₀ := nonneg_of_confining_of_neg_le hE₀_conf hE₀_low
  set s_A : ℝ := |L_A| * 2 ^ n_A
  have hs_A : 0 ≤ s_A := by positivity
  have hA_low : ∀ j x, ‖x‖ ≤ 1 → |A x j| ≤ s_A := fun j x hx =>
    (hAb j x).trans (mul_le_mul (le_abs_self _)
      (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x‖ ≤ 2) _)
      (by positivity) (abs_nonneg _))
  set C_ψ : ℝ := (1 + |M₀| + |M₁|) ^ Fintype.card R
  have hfb_p : ∀ σ : R → E × ℝ, |f (fun r => (σ r).1)| ≤ |C_f| * ∏ r, (1 + ‖σ r‖) ^ m_f :=
    abs_comp_le_prod_of_injective hfb norm_fst_le Function.injective_id
  have hcoord : ∀ k : K,
      Integrable (fun w => w k * ∫ σ : R → E × ℝ,
          (f (fun r => (σ r).1) * B (σ i₀).1 k) * ∏ r, ψ r (S w (σ r))
          ∂(Measure.pi fun _ : R => ν w)) γ_sh ∧
        (∀ j : R, Integrable (fun w => ∫ σ : R → E × ℝ,
            (f (fun r => (σ r).1) * B (σ i₀).1 k) * A (σ j).1 k *
              (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))
            ∂(Measure.pi fun _ : R => ν w)) γ_sh) ∧
        Integrable (fun w => ∫ σ : Option R → E × ℝ,
            (f (fun r => (σ (some r)).1) * B (σ (some i₀)).1 k) * A (σ none).1 k *
              (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none))
            ∂(Measure.pi fun _ : Option R => ν w)) γ_sh ∧
        ∫ w, w k * (∫ σ : R → E × ℝ,
            (f (fun r => (σ r).1) * B (σ i₀).1 k) * ∏ r, ψ r (S w (σ r))
            ∂(Measure.pi fun _ : R => ν w)) ∂γ_sh =
          (∑ j : R, ∫ w, ∫ σ : R → E × ℝ,
              (f (fun r => (σ r).1) * B (σ i₀).1 k) * A (σ j).1 k *
                (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))
              ∂(Measure.pi fun _ : R => ν w) ∂γ_sh) -
            (Fintype.card R : ℝ) * ∫ w, ∫ σ : Option R → E × ℝ,
              (f (fun r => (σ (some r)).1) * B (σ (some i₀)).1 k) * A (σ none).1 k *
                (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none))
              ∂(Measure.pi fun _ : Option R => ν w) ∂γ_sh := fun k => by
    have hfk_m : Measurable fun a : R → E => f a * B (a i₀) k :=
      hf.mul ((hBm k).comp (measurable_pi_apply i₀))
    have hfk_b : ∀ a : R → E, |f a * B (a i₀) k| ≤
        (|C_f| * |L_B|) * ∏ r, (1 + ‖a r‖) ^ (m_f + n_B) := fun a => by
      have hfa : |f a| ≤ |C_f| * ∏ r, (1 + ‖a r‖) ^ m_f :=
        (hfb a).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
          (Finset.prod_nonneg fun _ _ => by positivity))
      have hBa : |B (a i₀) k| ≤ |L_B| * ∏ r, (1 + ‖a r‖) ^ n_B :=
        ((hBb k (a i₀)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))).trans
          (mul_le_mul_of_nonneg_left (one_add_norm_pow_le_prod a n_B i₀) (abs_nonneg _))
      exact abs_mul_le_mul_prod_one_add_norm_pow hfa hBa
    exact stein_coord_pi_tilted_prod_gaussianReal μ hκ hB₀ hc₀ hE₀m hE₀_conf hE₀_low
      A hAm hAb c_A hu hu0 hD₁ ψ hψd hM₀ hM₁ hfk_m hfk_b k
  -- Integrability of the `c_B * (σ i₀).2` piece under `γ_sh`:
  obtain ⟨_, -, hI_ξ⟩ :=
    exists_integrable_and_abs_le_integral_pi_tilted_prod_gaussianReal
      (K := K) (ι := R) μ hκ (m_f + 1)
  have hξ_LHS_i : Integrable (fun w => ∫ σ : R → E × ℝ,
      f (fun r => (σ r).1) * (c_B * (σ i₀).2) * ∏ r, ψ r (S w (σ r))
      ∂(Measure.pi fun _ : R => ν w)) γ_sh := by
    refine (hI_ξ hB₀ hc₀ hE₀m hE₀_conf hE₀_low A hAm hs_A hA_low c_A hu hu0 hD₁
      (G := fun w σ => f (fun r => (σ r).1) * (c_B * (σ i₀).2) * ∏ r, ψ r (S w (σ r)))
      (((hf.comp (measurable_pi_iff.2 fun r =>
        measurable_fst.comp ((measurable_pi_apply r).comp measurable_snd))).mul
        ((measurable_snd.comp ((measurable_pi_apply i₀).comp measurable_snd)).const_mul c_B)).mul
        (Finset.measurable_prod _ fun r _ =>
          (hψd r).continuous.measurable.comp
            (measurable_dotProduct_add_mul_snd_apply (ι := R) hAm c_A r)))
      (C₀ := |C_f| * (|c_B| * C_ψ)) (C₁ := 0) (by positivity) le_rfl fun w σ => ?_).2
    rw [zero_mul, add_zero, mul_assoc]
    have h2 : |(c_B * (σ i₀).2) * ∏ r, ψ r (S w (σ r))| ≤
        (|c_B| * C_ψ) * ∏ r, (1 + ‖σ r‖) ^ 1 := by
      rw [abs_mul, abs_mul]
      have hξ : |(σ i₀).2| ≤ ∏ r, (1 + ‖σ r‖) ^ 1 := by
        have h0 : |(σ i₀).2| ≤ (1 + ‖σ i₀‖) ^ 1 := by
          rw [pow_one]
          exact ((by simpa using norm_snd_le (σ i₀) : |(σ i₀).2| ≤ ‖σ i₀‖)).trans
            (le_add_of_nonneg_left zero_le_one)
        exact h0.trans (one_add_norm_pow_le_prod σ 1 i₀)
      have hpr : |∏ r, ψ r (S w (σ r))| ≤ C_ψ :=
        abs_prod_le_one_add_pow hM₀ M₁ _ fun r => S w (σ r)
      calc |c_B| * |(σ i₀).2| * |∏ r, ψ r (S w (σ r))|
          ≤ |c_B| * (∏ r, (1 + ‖σ r‖) ^ 1) * C_ψ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hξ (abs_nonneg _)) hpr (abs_nonneg _)
              (by positivity)
        _ = (|c_B| * C_ψ) * ∏ r, (1 + ‖σ r‖) ^ 1 := by ring
    exact abs_mul_le_mul_prod_one_add_norm_pow (hfb_p σ) h2
  obtain ⟨_, -, hI_ξR⟩ :=
    exists_integrable_and_abs_le_integral_pi_tilted_prod_gaussianReal (K := K) (ι := R) μ hκ m_f
  have hξ_RHS_i : Integrable (fun w => c_B * c_A * ∫ σ : R → E × ℝ,
      f (fun r => (σ r).1) * (ψ_d i₀ (S w (σ i₀)) *
        ∏ r ∈ Finset.univ.erase i₀, ψ r (S w (σ r)))
      ∂(Measure.pi fun _ : R => ν w)) γ_sh := by
    have hi₀_m := measurable_dotProduct_add_mul_snd_apply (ι := R) hAm c_A i₀
    refine (hI_ξR hB₀ hc₀ hE₀m hE₀_conf hE₀_low A hAm hs_A hA_low c_A hu hu0 hD₁
      (G := fun w σ => f (fun r => (σ r).1) * (ψ_d i₀ (S w (σ i₀)) *
        ∏ r ∈ Finset.univ.erase i₀, ψ r (S w (σ r))))
      ((hf.comp (measurable_pi_iff.2 fun r =>
        measurable_fst.comp ((measurable_pi_apply r).comp measurable_snd))).mul
        ((((measurable_deriv (ψ i₀)).comp hi₀_m).add
          (((hψd i₀).continuous.measurable.comp hi₀_m).mul
            ((measurable_deriv u).comp hi₀_m))).mul
          (Finset.measurable_prod _ fun r _ =>
            (hψd r).continuous.measurable.comp
              (measurable_dotProduct_add_mul_snd_apply (ι := R) hAm c_A r))))
      (C₀ := |C_f| * ((1 + |D₁|) * C_ψ)) (C₁ := 0) (by positivity) le_rfl fun w σ => ?_).2.const_mul
      (c_B * c_A)
    rw [zero_mul, add_zero, abs_mul]
    exact (mul_le_mul (hfb_p σ) (abs_tiltedDeriv_mul_prod_erase_le hM₀ hM₁ hD₁ i₀
      fun r => S w (σ r)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  -- Pointwise in `w`, combine the `K` coordinates and `(σ i₀).2` inside the replica integrals!
  have hν_prob_int : ∀ w : K → ℝ,
      IsProbabilityMeasure (ν w) ∧
      (∀ k : K, Integrable (fun σ : R → E × ℝ =>
        (f (fun r => (σ r).1) * B (σ i₀).1 k) * ∏ r, ψ r (S w (σ r)))
        (Measure.pi fun _ : R => ν w)) ∧
      Integrable (fun σ : R → E × ℝ =>
        f (fun r => (σ r).1) * (c_B * (σ i₀).2) * ∏ r, ψ r (S w (σ r)))
        (Measure.pi fun _ : R => ν w) ∧
      (∀ (j : R) (k : K), Integrable (fun σ : R → E × ℝ =>
        (f (fun r => (σ r).1) * B (σ i₀).1 k) * A (σ j).1 k *
          (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r))))
        (Measure.pi fun _ : R => ν w)) ∧
      Integrable (fun σ : R → E × ℝ =>
        f (fun r => (σ r).1) * (ψ_d i₀ (S w (σ i₀)) *
          ∏ r ∈ Finset.univ.erase i₀, ψ r (S w (σ r))))
        (Measure.pi fun _ : R => ν w) ∧
      (∀ k : K, Integrable (fun σ : Option R → E × ℝ =>
        (f (fun r => (σ (some r)).1) * B (σ (some i₀)).1 k) * A (σ none).1 k *
          (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none)))
        (Measure.pi fun _ : Option R => ν w)) := fun w => by
    have hν_eq : ν w = (μ.prod (volume : Measure ℝ)).tilted
        (fun p => E₀ p.1 + u (S w p) - p.2 ^ 2 / 2) :=
      tilted_prod_gaussianReal_zero_one μ _
    have hκ' : 0 < min κ (1 / 2) := lt_min hκ (by positivity)
    have hSm : Measurable (S w) :=
      (Finset.measurable_sum _ fun j _ => ((hAm j).comp measurable_fst).mul_const (w j)).add
        (measurable_snd.const_mul c_A)
    have hem : Measurable fun p : E × ℝ => E₀ p.1 + u (S w p) - p.2 ^ 2 / 2 :=
      ((hE₀m.comp measurable_fst).add (hu.continuous.measurable.comp hSm)).sub
        ((measurable_snd.pow_const 2).div_const 2)
    have hconf : ∀ p : E × ℝ, E₀ p.1 + u (S w p) - p.2 ^ 2 / 2 ≤
        0 + B₀ * ‖p‖ - min κ (1 / 2) * ‖p‖ ^ 2 :=
      prod_gaussian_exponent_confining hκ hB₀ hE₀_conf hu0 _
    have hprob : IsProbabilityMeasure (ν w) := by
      rw [hν_eq]; exact isProbabilityMeasure_tilted
        (integrable_exp_of_confining (μ := μ.prod volume) hκ' hem.aestronglyMeasurable hconf)
    have hpr_R_le : ∀ σ : R → E × ℝ, |∏ r, ψ r (S w (σ r))| ≤ C_ψ := fun σ =>
      abs_prod_le_one_add_pow hM₀ M₁ _ fun r => S w (σ r)
    have hpr_O_le : ∀ σ : Option R → E × ℝ, |∏ r, ψ r (S w (σ (some r)))| ≤ C_ψ := fun σ =>
      abs_prod_le_one_add_pow hM₀ M₁ _ fun r => S w (σ (some r))
    have hψd_le : ∀ (j : R) (σ : R → E × ℝ),
        |ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r))| ≤
          (1 + |D₁|) * C_ψ := fun j σ =>
      abs_tiltedDeriv_mul_prod_erase_le hM₀ hM₁ hD₁ j fun r => S w (σ r)
    have hf_R : Measurable fun σ : R → E × ℝ => f (fun r => (σ r).1) :=
      hf.comp (measurable_pi_iff.2 fun r => measurable_fst.comp (measurable_pi_apply r))
    have hf_O : Measurable fun σ : Option R → E × ℝ => f (fun r => (σ (some r)).1) :=
      hf.comp (measurable_pi_iff.2 fun r => measurable_fst.comp (measurable_pi_apply (some r)))
    have hpr_R : Measurable fun σ : R → E × ℝ => ∏ r, ψ r (S w (σ r)) :=
      Finset.measurable_prod _ fun r _ =>
        (hψd r).continuous.measurable.comp (hSm.comp (measurable_pi_apply r))
    have hψd_m : ∀ j : R, Measurable fun σ : R → E × ℝ =>
        ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)) := fun j =>
      (((measurable_deriv (ψ j)).comp (hSm.comp (measurable_pi_apply j))).add
        (((hψd j).continuous.measurable.comp (hSm.comp (measurable_pi_apply j))).mul
          ((measurable_deriv u).comp (hSm.comp (measurable_pi_apply j))))).mul
        (Finset.measurable_prod _ fun r _ =>
          (hψd r).continuous.measurable.comp (hSm.comp (measurable_pi_apply r)))
    have hB_R : ∀ (k : K) (o : R) (σ : R → E × ℝ),
        |B (σ o).1 k| ≤ |L_B| * ∏ o', (1 + ‖σ o'‖) ^ n_B := fun k o σ =>
      ((hBb k (σ o).1).trans (mul_le_mul (le_abs_self _)
        (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le (σ o)) 1) _)
        (by positivity) (abs_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (one_add_norm_pow_le_prod σ n_B o) (abs_nonneg _))
    have hA_R : ∀ (k : K) (o : R) (σ : R → E × ℝ),
        |A (σ o).1 k| ≤ |L_A| * ∏ o', (1 + ‖σ o'‖) ^ n_A := fun k o σ =>
      ((hAb k (σ o).1).trans (mul_le_mul (le_abs_self _)
        (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le (σ o)) 1) _)
        (by positivity) (abs_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (one_add_norm_pow_le_prod σ n_A o) (abs_nonneg _))
    have hB_O : ∀ (k : K) (o : Option R) (σ : Option R → E × ℝ),
        |B (σ o).1 k| ≤ |L_B| * ∏ o', (1 + ‖σ o'‖) ^ n_B := fun k o σ =>
      ((hBb k (σ o).1).trans (mul_le_mul (le_abs_self _)
        (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le (σ o)) 1) _)
        (by positivity) (abs_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (one_add_norm_pow_le_prod σ n_B o) (abs_nonneg _))
    have hA_O : ∀ (k : K) (o : Option R) (σ : Option R → E × ℝ),
        |A (σ o).1 k| ≤ |L_A| * ∏ o', (1 + ‖σ o'‖) ^ n_A := fun k o σ =>
      ((hAb k (σ o).1).trans (mul_le_mul (le_abs_self _)
        (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le (σ o)) 1) _)
        (by positivity) (abs_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (one_add_norm_pow_le_prod σ n_A o) (abs_nonneg _))
    refine ⟨hprob, fun k => ?_, ?_, fun j k => ?_, ?_, fun k => ?_⟩
    · refine integrable_pi_tilted_prod_gaussianReal_of_poly μ hκ hB₀ hE₀m hE₀_conf A hAm c_A
        hu hu0 w _ ((hf_R.mul ((hBm k).comp (measurable_fst.comp (measurable_pi_apply i₀)))).mul
          hpr_R) (C := (|C_f| * |L_B|) * C_ψ) (m := m_f + n_B) (fun σ : R → E × ℝ => ?_)
      have h1 := abs_mul_le_mul_prod_one_add_norm_pow (hfb_p σ) (hB_R k i₀ σ)
      rw [abs_mul]
      exact (mul_le_mul h1 (hpr_R_le σ) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · refine integrable_pi_tilted_prod_gaussianReal_of_poly μ hκ hB₀ hE₀m hE₀_conf A hAm c_A
        hu hu0 w _ ((hf_R.mul ((measurable_snd.comp (measurable_pi_apply i₀)).const_mul c_B)).mul
          hpr_R) (C := |C_f| * (|c_B| * C_ψ)) (m := m_f + 1) (fun σ : R → E × ℝ => ?_)
      have hξ : |c_B * (σ i₀).2| ≤ |c_B| * ∏ r, (1 + ‖σ r‖) ^ 1 := by
        rw [abs_mul]
        have h0 : |(σ i₀).2| ≤ (1 + ‖σ i₀‖) ^ 1 := by
          rw [pow_one]
          have hsnd : |(σ i₀).2| ≤ ‖σ i₀‖ := by
            rw [← Real.norm_eq_abs]; exact norm_snd_le (σ i₀)
          exact hsnd.trans (le_add_of_nonneg_left zero_le_one)
        exact mul_le_mul_of_nonneg_left (h0.trans (one_add_norm_pow_le_prod σ 1 i₀)) (abs_nonneg _)
      have h2 : |(c_B * (σ i₀).2) * ∏ r, ψ r (S w (σ r))| ≤
          (|c_B| * C_ψ) * ∏ r, (1 + ‖σ r‖) ^ 1 := by
        rw [abs_mul]
        exact (mul_le_mul hξ (hpr_R_le σ) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have h3 := abs_mul_le_mul_prod_one_add_norm_pow (hfb_p σ) h2
      simpa only [mul_assoc] using h3
    · refine integrable_pi_tilted_prod_gaussianReal_of_poly μ hκ hB₀ hE₀m hE₀_conf A hAm c_A
        hu hu0 w _ (((hf_R.mul ((hBm k).comp (measurable_fst.comp (measurable_pi_apply i₀)))).mul
          ((hAm k).comp (measurable_fst.comp (measurable_pi_apply j)))).mul (hψd_m j))
        (C := ((|C_f| * |L_B|) * |L_A|) * ((1 + |D₁|) * C_ψ)) (m := (m_f + n_B) + n_A)
        (fun σ : R → E × ℝ => ?_)
      have h12 := abs_mul_le_mul_prod_one_add_norm_pow
        (abs_mul_le_mul_prod_one_add_norm_pow (hfb_p σ) (hB_R k i₀ σ)) (hA_R k j σ)
      rw [abs_mul]
      exact (mul_le_mul h12 (hψd_le j σ) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · refine integrable_pi_tilted_prod_gaussianReal_of_poly μ hκ hB₀ hE₀m hE₀_conf A hAm c_A
        hu hu0 w _ (hf_R.mul (hψd_m i₀)) (C := |C_f| * ((1 + |D₁|) * C_ψ)) (m := m_f)
        (fun σ : R → E × ℝ => ?_)
      rw [abs_mul]
      exact (mul_le_mul (hfb_p σ) (hψd_le i₀ σ) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · refine integrable_pi_tilted_prod_gaussianReal_of_poly μ hκ hB₀ hE₀m hE₀_conf A hAm c_A
        hu hu0 w _ ((((hf_O.mul
          ((hBm k).comp (measurable_fst.comp (measurable_pi_apply (some i₀))))).mul
          ((hAm k).comp (measurable_fst.comp (measurable_pi_apply none)))).mul
          (Finset.measurable_prod _ fun r _ =>
            (hψd r).continuous.measurable.comp (hSm.comp (measurable_pi_apply (some r))))).mul
          ((measurable_deriv u).comp (hSm.comp (measurable_pi_apply none))))
        (C := ((|C_f| * |L_B|) * |L_A|) * (C_ψ * |D₁|)) (m := (m_f + n_B) + n_A)
        (fun σ : Option R → E × ℝ => ?_)
      have hf_o : |f (fun r => (σ (some r)).1)| ≤ |C_f| * ∏ o, (1 + ‖σ o‖) ^ m_f :=
        abs_comp_some_le_prod hfb_p σ
      have h12 : |(f fun r => (σ (some r)).1) * B (σ (some i₀)).1 k * A (σ none).1 k| ≤
          (|C_f| * |L_B| * |L_A|) * ∏ o, (1 + ‖σ o‖) ^ ((m_f + n_B) + n_A) :=
        abs_mul_le_mul_prod_one_add_norm_pow
          (abs_mul_le_mul_prod_one_add_norm_pow hf_o (hB_O k (some i₀) σ)) (hA_O k none σ)
      have h34 : |(∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none))| ≤ C_ψ * |D₁| := by
        rw [abs_mul]
        exact mul_le_mul (hpr_O_le σ) ((hD₁ _).trans (le_abs_self _)) (abs_nonneg _) (by positivity)
      rw [mul_assoc (_ * _ * _), abs_mul]
      exact (mul_le_mul h12 h34 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  -- Pointwise decompositions in `w`:
  have hLHS_pt : ∀ w : K → ℝ,
      (∫ σ : R → E × ℝ, f (fun r => (σ r).1) * W w (σ i₀) * ∏ r, ψ r (S w (σ r))
        ∂(Measure.pi fun _ : R => ν w)) =
      (∑ k : K, w k * ∫ σ : R → E × ℝ,
          (f (fun r => (σ r).1) * B (σ i₀).1 k) * ∏ r, ψ r (S w (σ r))
          ∂(Measure.pi fun _ : R => ν w)) +
        ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * (c_B * (σ i₀).2) * ∏ r, ψ r (S w (σ r))
          ∂(Measure.pi fun _ : R => ν w) := fun w => by
    obtain ⟨_, hk_i, hξ_i, -, -, -⟩ := hν_prob_int w
    have hpt : ∀ σ : R → E × ℝ,
        f (fun r => (σ r).1) * W w (σ i₀) * ∏ r, ψ r (S w (σ r)) =
        (∑ k : K, w k * ((f (fun r => (σ r).1) * B (σ i₀).1 k) * ∏ r, ψ r (S w (σ r)))) +
          f (fun r => (σ r).1) * (c_B * (σ i₀).2) * ∏ r, ψ r (S w (σ r)) := fun σ => by
      dsimp only [W, dotProduct]
      rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hpt]
    rw [integral_add (integrable_finsetSum _ fun k _ => (hk_i k).const_mul (w k)) hξ_i,
      integral_finsetSum _ fun k _ => (hk_i k).const_mul (w k)]
    congr 1; exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  have hRHS1_pt : ∀ (j : R) (w : K → ℝ),
      (∫ σ : R → E × ℝ, f (fun r => (σ r).1) *
          (B (σ i₀).1 ⬝ᵥ A (σ j).1 + if j = i₀ then c_B * c_A else 0) *
          (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))
        ∂(Measure.pi fun _ : R => ν w)) =
      (∑ k : K, ∫ σ : R → E × ℝ,
          (f (fun r => (σ r).1) * B (σ i₀).1 k) * A (σ j).1 k *
            (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))
          ∂(Measure.pi fun _ : R => ν w)) +
        if j = i₀ then c_B * c_A * ∫ σ : R → E × ℝ,
            f (fun r => (σ r).1) *
              (ψ_d i₀ (S w (σ i₀)) * ∏ r ∈ Finset.univ.erase i₀, ψ r (S w (σ r)))
            ∂(Measure.pi fun _ : R => ν w)
          else 0 := fun j w => by
    obtain ⟨_, -, -, hjk_i, hξR_i, -⟩ := hν_prob_int w
    by_cases hji : j = i₀
    · subst hji
      simp only [↓reduceIte]
      have hpt : ∀ σ : R → E × ℝ,
          f (fun r => (σ r).1) * (B (σ j).1 ⬝ᵥ A (σ j).1 + c_B * c_A) *
            (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r))) =
          (∑ k : K, (f (fun r => (σ r).1) * B (σ j).1 k) * A (σ j).1 k *
              (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))) +
            (c_B * c_A) * (f (fun r => (σ r).1) *
              (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))) := fun σ => by
        dsimp only [dotProduct]
        rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun k _ => by ring
        · ring
      simp_rw [hpt]
      rw [integral_add (integrable_finsetSum _ fun k _ => hjk_i j k) (hξR_i.const_mul _),
        integral_finsetSum _ fun k _ => hjk_i j k, integral_const_mul]
    · simp only [hji, ↓reduceIte, add_zero]
      have hpt : ∀ σ : R → E × ℝ,
          f (fun r => (σ r).1) * (B (σ i₀).1 ⬝ᵥ A (σ j).1) *
            (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r))) =
          ∑ k : K, (f (fun r => (σ r).1) * B (σ i₀).1 k) * A (σ j).1 k *
            (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r))) := fun σ => by
        dsimp only [dotProduct]
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hpt]
      exact integral_finsetSum _ fun k _ => hjk_i j k
  have hRHS2_pt : ∀ w : K → ℝ,
      (∫ σ : Option R → E × ℝ, f (fun r => (σ (some r)).1) *
          (B (σ (some i₀)).1 ⬝ᵥ A (σ none).1) *
          (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none))
        ∂(Measure.pi fun _ : Option R => ν w)) =
      ∑ k : K, ∫ σ : Option R → E × ℝ,
        (f (fun r => (σ (some r)).1) * B (σ (some i₀)).1 k) * A (σ none).1 k *
          (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none))
        ∂(Measure.pi fun _ : Option R => ν w) := fun w => by
    obtain ⟨_, -, -, -, -, hopt_i⟩ := hν_prob_int w
    have hpt : ∀ σ : Option R → E × ℝ,
        f (fun r => (σ (some r)).1) * (B (σ (some i₀)).1 ⬝ᵥ A (σ none).1) *
          (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none)) =
        ∑ k : K, (f (fun r => (σ (some r)).1) * B (σ (some i₀)).1 k) * A (σ none).1 k *
          (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none)) := fun σ => by
      dsimp only [dotProduct]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hpt]
    exact integral_finsetSum _ fun k _ => hopt_i k
  -- Assemble all four claims!
  have h1_int : Integrable (fun w => ∫ σ : R → E × ℝ,
      f (fun r => (σ r).1) * W w (σ i₀) * ∏ r, ψ r (S w (σ r))
      ∂(Measure.pi fun _ : R => ν w)) γ_sh := by
    simp_rw [hLHS_pt]
    exact (integrable_finsetSum _ fun k _ => (hcoord k).1).add hξ_LHS_i
  have h2_int : ∀ j : R, Integrable (fun w => ∫ σ : R → E × ℝ,
      f (fun r => (σ r).1) *
        (B (σ i₀).1 ⬝ᵥ A (σ j).1 + if j = i₀ then c_B * c_A else 0) *
        (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))
      ∂(Measure.pi fun _ : R => ν w)) γ_sh := fun j => by
    simp_rw [hRHS1_pt j]
    refine (integrable_finsetSum _ fun k _ => (hcoord k).2.1 j).add ?_
    by_cases hji : j = i₀
    · simp only [hji, ↓reduceIte]; exact hξ_RHS_i
    · simp only [hji, ↓reduceIte]; exact integrable_zero _ _ _
  have h3_int : Integrable (fun w => ∫ σ : Option R → E × ℝ,
      f (fun r => (σ (some r)).1) * (B (σ (some i₀)).1 ⬝ᵥ A (σ none).1) *
        (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none))
      ∂(Measure.pi fun _ : Option R => ν w)) γ_sh := by
    simp_rw [hRHS2_pt]
    exact integrable_finsetSum _ fun k _ => (hcoord k).2.2.1
  refine ⟨h1_int, h2_int, h3_int, ?_⟩
  -- For the `(σ i₀).2` Stein piece:
  have hξ_eq : ∀ w : K → ℝ,
      (∫ σ : R → E × ℝ, f (fun r => (σ r).1) * (c_B * (σ i₀).2) * ∏ r, ψ r (S w (σ r))
        ∂(Measure.pi fun _ : R => ν w)) =
      c_B * c_A * ∫ σ : R → E × ℝ, f (fun r => (σ r).1) *
        (ψ_d i₀ (S w (σ i₀)) * ∏ r ∈ Finset.univ.erase i₀, ψ r (S w (σ r)))
        ∂(Measure.pi fun _ : R => ν w) := fun w => by
    have hcB_pull : (fun σ : R → E × ℝ =>
        f (fun r => (σ r).1) * (c_B * (σ i₀).2) * ∏ r, ψ r (S w (σ r))) =
      fun σ => c_B * (f (fun r => (σ r).1) * (σ i₀).2 * ∏ r, ψ r (S w (σ r))) :=
      funext fun _ => by ring
    have haw : Measurable fun x : E => A x ⬝ᵥ w :=
      Finset.measurable_sum _ fun k _ => (hAm k).mul_const (w k)
    rw [hcB_pull, integral_const_mul,
      integral_snd_pi_tilted_prod_gaussianReal μ hκ hB₀ hE₀m haw
        hE₀_conf c_A hu hu0 hD₁ ψ hψd hM₀ hM₁ hf hfb i₀]
    rw [← mul_assoc]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun _ => by dsimp only [ψ_d]; ring)
  simp_rw [hLHS_pt, hRHS1_pt, hRHS2_pt]
  rw [integral_add (integrable_finsetSum _ fun k _ => (hcoord k).1) hξ_LHS_i,
    integral_finsetSum _ fun k _ => (hcoord k).1]
  simp_rw [hξ_eq]
  have hsum_j : ∀ j : R,
      (∫ w, ((∑ k : K, ∫ σ : R → E × ℝ,
          (f (fun r => (σ r).1) * B (σ i₀).1 k) * A (σ j).1 k *
            (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))
          ∂(Measure.pi fun _ : R => ν w)) +
        if j = i₀ then c_B * c_A * ∫ σ : R → E × ℝ,
            f (fun r => (σ r).1) *
              (ψ_d i₀ (S w (σ i₀)) * ∏ r ∈ Finset.univ.erase i₀, ψ r (S w (σ r)))
            ∂(Measure.pi fun _ : R => ν w)
          else 0) ∂γ_sh) =
      (∑ k : K, ∫ w, ∫ σ : R → E × ℝ,
          (f (fun r => (σ r).1) * B (σ i₀).1 k) * A (σ j).1 k *
            (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))
          ∂(Measure.pi fun _ : R => ν w) ∂γ_sh) +
        if j = i₀ then ∫ w, c_B * c_A * ∫ σ : R → E × ℝ,
            f (fun r => (σ r).1) *
              (ψ_d i₀ (S w (σ i₀)) * ∏ r ∈ Finset.univ.erase i₀, ψ r (S w (σ r)))
            ∂(Measure.pi fun _ : R => ν w) ∂γ_sh
          else 0 := fun j => by
    by_cases hji : j = i₀
    · simp only [hji, ↓reduceIte]
      rw [integral_add (integrable_finsetSum _ fun k _ => (hcoord k).2.1 i₀) hξ_RHS_i,
        integral_finsetSum _ fun k _ => (hcoord k).2.1 i₀]
    · simp only [hji, ↓reduceIte, add_zero]
      exact integral_finsetSum _ fun k _ => (hcoord k).2.1 j
  simp_rw [hsum_j, (hcoord _).2.2.2]
  rw [integral_finsetSum _ fun k _ => (hcoord k).2.2.1, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  ring

end ConfinedExtended

end MeasureTheory
