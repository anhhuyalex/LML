/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.SmoothingDerivatives
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaNormalizedMarksWeightedBound
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityOverlapSharpRate
import TauCeti.Analysis.Calculus.Deriv.Second

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityMarked

/-!
# The Shcherbina--Tirozzi model: weighted auxiliary cavity derivatives

For each interior path time, split off a fixed part of the thermal Gaussian. The weighted
product of the smoothed marks then controls the second derivative in terms of an unmarked
moment on the original path. The unmarked moment is of order `1/(N+1)` when the spin
observable is a product of last spins; the observables of Theorem 3.2.14 carry four of them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix NNReal Topology SpinGlasses.DisorderNotation

namespace SpinGlasses

universe u

/-- On the auxiliary cavity path, a uniform bound on the unmarked product of two
truncated overlap deviations bounds the weighted second derivative of the marked average.
The constant is independent of the system size and the differentiation time. -/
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
  let ℓ : ℝ := Fintype.card R
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  refine ⟨2 * (ℓ * (2 * ℓ + 1) * ((ℓ + 2) * (2 * (ℓ + 2) + 1)) *
    K ^ Fintype.card (Option (Option (Option (Option R))))), by positivity, ?_⟩
  intro N M κ h hκ r rBar hrr t ht₀ ht₁ u hu₀ hud huD f hf C_f m hfb d hd q ρ hq hδ v₀ hv₀
    B_cov hCov
  have hu : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hDu (x : ℝ) : |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huD 1 le_rfl (by omega) x
  obtain ⟨A, hA_def⟩ : ∃ A, A = (1 + v₀) / 2 := ⟨_, rfl⟩
  have hA : 0 < A := by linarith [hv₀.1]
  have hAv : v₀ < A := by linarith [hv₀.2]
  have hA₁ : A < 1 := by linarith [hv₀.2]
  have hw₀ : A⁻¹ * v₀ ∈ Ioo (0 : ℝ) 1 := by
    rw [← div_eq_inv_mul]
    exact ⟨div_pos hv₀.1 hA, (div_lt_one hA).2 hAv⟩
  obtain ⟨W, X, Y, B, hW_def, ⟨hB, hW, hWd, hQb⟩, ⟨hOrth, hScaled, hXm, hXb⟩, hsplit⟩ :=
    exists_shcherbinaTirozziAuxCavity_split_path n D (M := M) (h := h) hκ r hrr ht₀ ht₁ hu₀
      hud huD hq (hδ₀.trans_le hδ.1) hA hA₁
  have hlocal := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hv₀.1 hAv) fun v hv =>
    hsplit hf hfb d (fun i => ((Finset.single_le_sum (fun j _ => Nat.zero_le (d j))
      (Finset.mem_univ i)).trans hd).trans (by omega)) v (Ioo_subset_Icc_self hv)
  have hs (p : Prop) [Decidable p] : |if p then Real.sqrt (A * (ρ - q)) ^ 2 else 0| ≤
      Real.sqrt (A * (ρ - q)) ^ 2 := by split <;> simp
  have hinj {S : Type u} : Function.Injective fun i : S => (some (some i) : Option (Option S)) :=
    (Option.some_injective (Option S)).comp (Option.some_injective S)
  have hWeighted := mul_abs_iteratedDeriv_two_integral_integral_pi_tilted_prod_gaussianReal_sqrt_le
    (volume : Measure (ℝ^(N + 1))) cavLaw[N, M, r] hκ (fun _ => by positivity)
    (integrable_cavity_confinement_pow κ h r hrr (fun _ => u) ((abs_nonneg _).trans (hDu 0)))
    (measurable_cavity_exponent (fun _ => hu.continuous.measurable) t)
    (fun d σ =>
      neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr ht₀ ht₁ (fun _ => hu₀) d.2.1 d.2.2 σ)
    (fun d _ hσ =>
      le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one κ h d.1 hrr ht₀ ht₁ (fun _ => hu)
      (fun _ => hDu) d.2.1 d.2.2 hσ)
    X Y hXm hXb hOrth (Real.sqrt (A * (ρ - q))) (fun x => (hW x).1) (fun x => (hW x).2)
    hWd hB hQb d hd hf hfb hw₀ (s := 1 - A) (B_cov := A ^ 2 * B_cov) (sub_nonneg.2 hA₁.le)
    (fun e he x => by
      rw [hW_def]
      exact hMarks u ⟨0, hu₀⟩ hud huD (ρ - q) hδ (1 - A) ⟨sub_nonneg.2 hA₁.le, by linarith⟩
        Finset.univ e x he)
    (fun a b i j => by
      -- the averages of the products of two overlap deviations on the split path
      have hab := hsplit (continuous_abs.measurable.comp (measurable_comp_mul_dotProduct_sub hXm
          (measurable_comp_mul_dotProduct_sub hXm hf (fun k => some (some k)) a b
            (Y ⬝ᵥ Y + if a = b then Real.sqrt (A * (ρ - q)) ^ 2 else 0))
          (fun k => some (some k)) i j
            (Y ⬝ᵥ Y + if i = j then Real.sqrt (A * (ρ - q)) ^ 2 else 0)))
        (fun σ => (abs_abs _).trans_le (abs_comp_mul_dotProduct_sub_le (Y := Y) hXb
          (abs_comp_mul_dotProduct_sub_le (Y := Y) hXb hfb hinj (hs _) a b) hinj (hs _) i j σ))
        (fun _ => 0) (fun _ => Nat.zero_le _) v₀ ⟨hv₀.1.le, hAv.le⟩
      refine hab.symm.trans_le (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
        (hCov (some (some a)) (some (some b)) i j) (sq_nonneg A)))
      rw [← shcherbinaTirozziAuxCavityMarked_const_mul]
      refine congrArg (shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u · _ v₀)
        (funext fun σ => ?_)
      simp only [Function.comp_apply, hScaled, Option.some_inj]
      rw [← abs_of_nonneg (sq_nonneg A), ← abs_mul]
      refine congrArg _ ?_
      simp only [Function.comp_def]
      ring)
  have hscale {J : ℝ → ℝ} {T : ℝ} (h1 : (1 - A) * |iteratedDeriv 2 J (A⁻¹ * v₀)| ≤ T)
      (h2 : shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u f d =ᶠ[𝓝 v₀]
        fun v => J (A⁻¹ * v)) :
      (1 - v₀) * |iteratedDeriv 2 (shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u f d) v₀|
        ≤ 2 * A⁻¹ ^ 2 * T := by
    rw [h2.iteratedDeriv_eq 2, TauCeti.iteratedDeriv_comp_mul_left]
    change (1 - v₀) * |A⁻¹ ^ 2 * iteratedDeriv 2 J (A⁻¹ * v₀)| ≤ _
    rw [abs_mul, abs_of_nonneg (sq_nonneg A⁻¹), show 1 - v₀ = 2 * (1 - A) by rw [hA_def]; ring]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * A⁻¹ ^ 2)).trans_eq' ?_
    ring
  exact (hscale hWeighted hlocal).trans_eq (by dsimp only [ℓ]; rw [Finset.card_univ]; field_simp)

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
    let P_full := (Measure.pi fun _ : Fin (M + 1) =>
      Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    let G_full (p : (Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
      (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziHamiltonian κ h (fun _ => u) p.1 p.2 x
    let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
    let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ x, x i ∂(G_full p)) ^ 2 ∂P_full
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
    P_full G_full ρ q v₀ hv
  have hκpos := hκ₀.trans_le hκ
  have hgrow := neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hDu huD₀
  obtain ⟨hq, hqρ, hρQ, -⟩ := hphys N (M + 1) κ h D u hκ hh hM hconc hu₀ hgrow hu1 hu2 hDu hD₂
  obtain ⟨hYLp, hYi, hYb⟩ := hlast (J := R) N M κ h t v₀ q ρ rBar r u D a
    hκ hh ht hv hrr hr (Nat.le_succ M |>.trans hM) hconc hu₀ hu1 hu2 hDu hD₂
  have hc (i j : R) := integral_integral_pi_overlap_shcherbinaTirozziCavity_one
    (N := N) (M := M + 1) (h := h) (r := (r : ℝ)) (rBar := rBar)
    hκpos (fun _ => hu1.continuous.measurable) (fun _ => hu₀) i j P_full (gaussianReal 0 r)
  have hcb (i j : R) : |(if i = j then ρ else q)| ≤ Q := by
    split
    · rw [abs_of_nonneg (hq.trans hqρ)]
      exact hρQ
    · rw [abs_of_nonneg hq]
      exact hqρ.trans hρQ
  have hb := (hmoment N M κ h t v₀ q ρ rBar r u i j k l (if i = j then ρ else q)
    (if k = l then ρ else q) hκ hh ht hv hq hqρ hρQ hrr hr hdiff hM hN hconc hu₀ hu1 hu2 hDu hD₂
    huD₀ (hc i j) (hc k l) (hcb i j) (hcb k l) (F := fun σ => ∏ z, (σ (a z)).1 (Fin.last N))
    (by fun_prop) hYLp hYi).2
  exact hb.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hYb)
    (by positivity)).trans_eq (by ring))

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
    let P_full := (Measure.pi fun _ : Fin (M + 1) =>
      Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    let G_full (p : (Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
      (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziHamiltonian κ h (fun _ => u) p.1 p.2 x
    let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
    let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ x, x i ∂(G_full p)) ^ 2 ∂P_full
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
    P_full G_full ρ q hδ v₀ hv₀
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
  obtain ⟨hq, hqρ, hρQ, -⟩ := hphys N (M + 1) κ h D u hκ hh hM hconc hu₀ hgrow hu1 hu2 hDu hD₂
  have hgap : ρ - q ∈ Icc δ₀ Q := ⟨hδ, (sub_le_self _ hq).trans hρQ⟩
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
      (fun z => e (a z)) i j k l hv
  have hw := hweighted hκpos r hrr ht.1 ht.2 hu₀ hud huD hfm hf_b d hd hq hgap hv₀ hCov
  exact hw.trans_eq (by rw [mul_div_assoc])

end SpinGlasses
