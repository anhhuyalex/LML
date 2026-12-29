/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.SmoothingDerivatives
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaNormalizedMarksWeightedBound
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityOverlapSharpRate
import TauCeti.Analysis.Calculus.Deriv.Second

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityMarked
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation
import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.PolyGrowth
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityLastSpinMoments
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSEquations

/-!
# The Shcherbina--Tirozzi model: weighted auxiliary cavity derivatives

For each interior path time, split off a fixed part of the thermal Gaussian. The weighted
product of the smoothed marks then controls the second derivative in terms of an unmarked
moment on the original path. The unmarked moment is of order `1/(N+1)` when the spin
observable is a product of last spins; the observables of Theorem 3.2.14 carry four of them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix NNReal Topology SpinGlasses.DisorderNotation SpinGlasses.ConstraintOverlaps

namespace SpinGlasses

universe u

/-- On the auxiliary cavity path, a uniform bound on the unmarked product of two
truncated overlap deviations bounds the weighted second derivative of the marked average.
The constant is independent of the system size and the differentiation time. The proof uses the
split path, on which every overlap deviation is multiplied by the time scale `A`. -/
theorem exists_mul_abs_iteratedDeriv_two_shcherbinaTirozziAuxCavity_le
    {R : Type u} [Fintype R] [DecidableEq R] (n : ℕ) (D : ℝ) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (δ₁ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {N M : ℕ} {κ h : ℝ}, 0 < κ → ∀ (r : ℝ≥0) {rBar : ℝ}, rBar ≤ r →
    ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ {u : ℝ → ℝ}, (∀ x, u x ≤ 0) →
    (∀ j < n + 2, Differentiable ℝ (iteratedDeriv j u)) →
    (∀ j, 1 ≤ j → j ≤ n + 2 → ∀ x, |iteratedDeriv j u x| ≤ D) →
    ∀ {f : (R → ℝ^(N + 1)) → ℝ}, Measurable f →
    ∀ {C_f : ℝ} {m : ℕ}, (∀ σ, |f σ| ≤ C_f * ∏ i, (1 + ‖σ i‖) ^ m) →
    ∀ (d : R → ℕ), (∑ i, d i ≤ n) →
    ∀ {q ρ : ℝ}, 0 ≤ q → ρ - q ∈ Icc δ₀ δ₁ →
    ∀ {v₀ : ℝ}, v₀ ∈ Ioo (0 : ℝ) 1 → ∀ {B_cov : ℝ},
    (∀ a b i j : Option (Option (Option (Option R))),
      shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u
        (fun σ => |f (σ ∘ some ∘ some ∘ some ∘ some) *
          (cavOverlap[N, t, σ a, σ b] - if a = b then ρ else q) *
            (cavOverlap[N, t, σ i, σ j] - if i = j then ρ else q)|)
        (fun _ => 0) v₀ ≤ B_cov) →
    (1 - v₀) * |iteratedDeriv 2 (shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u f d)
      v₀| ≤ K * B_cov := by
  obtain ⟨K, hK, hMarks⟩ :=
    exists_mul_prod_abs_iteratedDeriv_integral_exp_comp_add_mul_gaussianReal_div_le
      (n + 2) (by omega) D hδ₀ δ₁
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  refine ⟨Fintype.card R * (2 * Fintype.card R + 1) * ((Fintype.card R + 2) *
    (2 * (Fintype.card R + 2) + 1)) * (2 * K ^ Fintype.card (Option (Option (Option (Option R))))),
    by positivity, ?_⟩
  intro N M κ h hκ r rBar hrr t ht₀ ht₁ u hu₀ hud huD f hf C_f m hfb d hd q ρ hq hδ v₀ hv₀
    B_cov hCov
  have hu : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hDu (x : ℝ) : |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huD 1 le_rfl (by omega) x
  obtain ⟨A, hA, hAv, hA₁, hA₂⟩ : ∃ A, 0 < A ∧ v₀ < A ∧ A < 1 ∧ 1 - v₀ = 2 * (1 - A) :=
    ⟨(1 + v₀) / 2, by linarith [hv₀.1], by linarith [hv₀.2], by linarith [hv₀.2], by ring⟩
  obtain ⟨_, X, Y, B, rfl, ⟨hB, hW, hWd, hQb⟩, ⟨hOrth, hScaled, hXm, hXb⟩, hsplit⟩ :=
    exists_shcherbinaTirozziAuxCavity_split_path n D (M := M) (h := h) hκ r hrr ht₀ ht₁ hu₀
      hud huD hq (hδ₀.trans_le hδ.1) hA hA₁
  have hinj {S : Type u} : Function.Injective fun i : S => (some (some i) : Option (Option S)) :=
    (Option.some_injective (Option S)).comp (Option.some_injective S)
  obtain ⟨_, _, hB₀, hmom, hEm, hE_le, hE_low⟩ :=
    exists_cavity_exponent_confinement (N := N) (M := M) (κ := κ) (h := h) r hrr ht₀ ht₁ hu hu₀ hDu
  have hWeighted := mul_abs_iteratedDeriv_two_integral_integral_pi_tilted_prod_gaussianReal_sqrt_le
    volume cavLaw[N, M, r] X Y (Real.sqrt (A * (ρ - q))) hκ hB₀ hmom hEm hE_le hE_low
    hXm hXb hOrth (fun x => (hW x).1) (fun x => (hW x).2) hWd hB hQb d hd hf hfb
    ⟨mul_pos (inv_pos.2 hA) hv₀.1, (inv_mul_lt_one₀ hA).2 hAv⟩ (s := 1 - v₀)
    (B_cov := A ^ 2 * B_cov) (sub_nonneg.2 hv₀.2.le)
    (fun e he x => by
      rw [hA₂, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hMarks u ⟨0, hu₀⟩ hud huD (ρ - q) hδ (1 - A)
        ⟨sub_nonneg.2 hA₁.le, by linarith⟩ Finset.univ e x he) zero_le_two)
    (fun a b i j => by
      obtain ⟨hGm, _, _, hGb⟩ := measurable_and_exists_abs_comp_mul_dotProduct_sub_mul_le hXm hXb
        hf hfb hinj hinj a b i j (Y ⬝ᵥ Y + if a = b then Real.sqrt (A * (ρ - q)) ^ 2 else 0)
        (Y ⬝ᵥ Y + if i = j then Real.sqrt (A * (ρ - q)) ^ 2 else 0)
      refine (hsplit (continuous_abs.measurable.comp hGm) (fun σ => (abs_abs _).trans_le (hGb σ))
        (fun _ => 0) (fun _ => Nat.zero_le _) v₀ ⟨hv₀.1.le, hAv.le⟩).symm.trans_le (le_of_eq_of_le
        ?_ (mul_le_mul_of_nonneg_left (hCov (some (some a)) (some (some b)) i j) (sq_nonneg A)))
      rw [← shcherbinaTirozziAuxCavityMarked_const_mul]
      refine congrArg (shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u · _ v₀)
        (funext fun σ => ?_)
      simp only [Function.comp_apply, hScaled, Option.some_inj]
      rw [← abs_of_nonneg (sq_nonneg A), ← abs_mul]
      exact congrArg _ (by simp only [Function.comp_def]; ring))
  have hlocal := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hv₀.1 hAv) fun v hv =>
    hsplit hf hfb d (fun i => (Finset.single_le_sum_of_canonicallyOrdered
      (Finset.mem_univ i)).trans (hd.trans (by omega))) v (Ioo_subset_Icc_self hv)
  rw [← Real.norm_eq_abs] at hWeighted
  exact (mul_norm_iteratedDeriv_le_of_eventuallyEq_comp_mul_left (a := A⁻¹) hWeighted
    hlocal).trans_eq (by
      rw [Real.norm_of_nonneg (inv_nonneg.2 hA.le), Finset.card_univ]; field_simp)

/-- The unmarked moment of a product of last spins times two centered truncated overlaps is of
order the inverse spin count along the auxiliary path. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_abs_mul_prod_last_mul_overlap_mul_le
    {R : Type u} [Fintype R] [DecidableEq R] (I : Type*) [Fintype I]
    (κ₀ h₀ D B_r B_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {N M : ℕ} {κ h : ℝ}, κ₀ ≤ κ → |h| ≤ h₀ →
    ∀ (r : ℝ≥0) {rBar : ℝ}, rBar ≤ r → (r : ℝ) ≤ B_r → (r : ℝ) - rBar ≤ B_diff →
    ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
    ∀ {u : ℝ → ℝ}, ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
    Differentiable ℝ u → Differentiable ℝ (deriv u) →
    (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
    ∀ (a : I → R) (i j k l : R),
    ∀ {ρ q : ℝ},
    ρ = ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, fun _ => u, d] ∂law[N + 1, M + 1] →
    q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂gibbs[κ, h, fun _ => u, d]) ^ 2
      ∂law[N + 1, M + 1] →
    ∀ {v₀ : ℝ}, v₀ ∈ Icc (0 : ℝ) 1 →
    ∫ w, ∫ σ : R → ℝ^(N + 1) × ℝ, |(∏ z, (σ (a z)).1 (Fin.last N)) *
          (cavOverlap[N, t, (σ i).1, (σ j).1] - if i = j then ρ else q) *
            (cavOverlap[N, t, (σ k).1, (σ l).1] - if k = l then ρ else q)|
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t v₀ q ρ u w)
        ∂auxLaw[N, M, r] ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨Q, _, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  obtain ⟨K_cov, hK_cov, hmoment⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_abs_mul_truncated_overlap_mul_le (J := R)
      κ₀ h₀ D Q B_r B_diff Q hκ₀
  obtain ⟨K_y, hK_y, hlast⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_prod_last_sq_le I κ₀ h₀ D B_r hκ₀
  refine ⟨K_cov * Real.sqrt K_y, by positivity, ?_⟩
  intro N M κ h hκ hh r rBar hrr hr hdiff t ht hM hN u hconc hu₀ huD₀ hu1 hu2 hDu hD₂ a i j k l
    ρ q hρ hq v₀ hv
  have hκpos := hκ₀.trans_le hκ
  have hgrow := neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hDu huD₀
  obtain ⟨hq0, hqρ, hρQ, -⟩ :=
    hphys N (M + 1) κ h D u hκ hh hM hconc hu₀ hgrow hu1 hu2 hDu hD₂ hρ hq rfl rfl
  obtain ⟨hYLp, hYi, hYb⟩ := hlast (J := R) N M κ h t v₀ q ρ rBar r u D a
    hκ hh ht hv hrr hr (Nat.le_succ M |>.trans hM) hconc hu₀ hu1 hu2 hDu hD₂
  have hc (i j : R) := integral_integral_pi_overlap_shcherbinaTirozziCavity_one
    (N := N) (M := M + 1) (h := h) (r := (r : ℝ)) (rBar := rBar)
    hκpos (fun _ => hu1.continuous.measurable) (fun _ => hu₀) i j
    (gaussianReal 0 r) hρ hq
  have hcb (i j : R) : |if i = j then ρ else q| ≤ Q :=
    abs_ite_le_of_nonneg hq0 hqρ hρQ
  have hb := (hmoment N M κ h t v₀ q ρ rBar r u i j k l (if i = j then ρ else q)
    (if k = l then ρ else q) hκ hh ht hv hq0 hqρ hρQ hrr hr hdiff hM hN hconc hu₀ hu1 hu2 hDu hD₂
    huD₀ (hc i j) (hc k l) (hcb i j) (hcb k l) (F := fun σ => ∏ z, (σ (a z)).1 (Fin.last N))
    (by fun_prop) hYLp hYi).2
  exact hb.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hYb)
    (by positivity)).trans_eq (by ring))

/-- For a product of last spins the weighted second derivative of the marked average is of order
the inverse spin count, if the gap `ρ - q` between the physical overlaps is bounded below. -/
theorem exists_mul_abs_iteratedDeriv_two_shcherbinaTirozziAuxCavity_prod_last_le
    {R : Type u} [Fintype R] (I : Type*) [Fintype I] (κ₀ h₀ D B_r B_diff : ℝ)
    (hκ₀ : 0 < κ₀) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {N M : ℕ} {κ h : ℝ}, κ₀ ≤ κ → |h| ≤ h₀ →
    ∀ (r : ℝ≥0) {rBar : ℝ}, rBar ≤ r → (r : ℝ) ≤ B_r → (r : ℝ) - rBar ≤ B_diff →
    ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
    ∀ {u : ℝ → ℝ}, ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
    (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
    (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
    ∀ (a : I → R) (d : R → ℕ), (∑ i, d i ≤ 2) →
    ∀ {ρ q : ℝ},
    ρ = ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, fun _ => u, d] ∂law[N + 1, M + 1] →
    q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂gibbs[κ, h, fun _ => u, d]) ^ 2
      ∂law[N + 1, M + 1] →
    δ₀ ≤ ρ - q →
    ∀ {v₀ : ℝ}, v₀ ∈ Ioo (0 : ℝ) 1 →
    (1 - v₀) * |iteratedDeriv 2 (shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u
      (fun σ => ∏ z, σ (a z) (Fin.last N)) d) v₀| ≤ K / ((N : ℝ) + 1) := by
  classical
  obtain ⟨Q, _, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  let T := Option (Option (Option (Option R)))
  obtain ⟨K_cov, hK_cov, hmoment⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_abs_mul_prod_last_mul_overlap_mul_le
      (R := T) I κ₀ h₀ D B_r B_diff hκ₀
  obtain ⟨K_w, hK_w, hweighted⟩ :=
    exists_mul_abs_iteratedDeriv_two_shcherbinaTirozziAuxCavity_le (R := R) 2 D hδ₀ Q
  refine ⟨K_w * K_cov, by positivity, ?_⟩
  intro N M κ h hκ hh r rBar hrr hr hdiff t ht hM hN u hconc hu₀ huD₀ hud huD a d hd
    ρ q hρ hq hδ v₀ hv₀
  let f (σ : R → ℝ^(N + 1)) := ∏ z, σ (a z) (Fin.last N)
  have hκpos := hκ₀.trans_le hκ
  have hu1 : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hu2 : Differentiable ℝ (deriv u) := by
    simpa only [iteratedDeriv_one] using hud 1 (by omega)
  have hDu : ∀ x, |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huD 1 le_rfl (by omega)
  have hD₂ : ∀ x, |deriv (deriv u) x| ≤ D := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using huD 2 (by omega) (by omega)
  have hgrow := neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hDu huD₀
  obtain ⟨hq0, hqρ, hρQ, -⟩ :=
    hphys N (M + 1) κ h D u hκ hh hM hconc hu₀ hgrow hu1 hu2 hDu hD₂ hρ hq rfl rfl
  have hgap : ρ - q ∈ Icc δ₀ Q := ⟨hδ, (sub_le_self _ hq0).trans hρQ⟩
  have hv := Ioo_subset_Icc_self hv₀
  let e (i : R) : T := some (some (some (some i)))
  have hlast_coord : Measurable (fun x : ℝ^(N + 1) => x (Fin.last N)) := by
    fun_prop
  have hfm : Measurable f :=
    Finset.measurable_prod _ fun z _ => hlast_coord.comp (measurable_pi_apply (a z))
  have hf_b (σ : R → ℝ^(N + 1)) : |f σ| ≤ 1 * ∏ k, (1 + ‖σ k‖) ^ Fintype.card I :=
    abs_prod_apply_le_prod_one_add_norm_pow σ a
  have hCov (i j k l : T) :
      shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u
        (fun σ => |f (σ ∘ e) * (cavOverlap[N, t, σ i, σ j] - if i = j then ρ else q) *
          (cavOverlap[N, t, σ k, σ l] - if k = l then ρ else q)|) (fun _ => 0) v₀ ≤
        K_cov / ((N : ℝ) + 1) := by
    rw [shcherbinaTirozziAuxCavityMarked_zero_order]
    exact hmoment hκ hh r hrr hr hdiff ht hM hN hconc hu₀ huD₀ hu1 hu2 hDu hD₂
      (fun z => e (a z)) i j k l hρ hq hv
  have hw := hweighted hκpos r hrr ht.1 ht.2 hu₀ hud huD hfm hf_b d hd hq0 hgap hv₀ hCov
  exact hw.trans_eq (by rw [mul_div_assoc])

end SpinGlasses
