/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SmoothingDerivatives
import LeanMachineLearning.ForMathlib.Probability.GibbsReplicaNormalizedMarksWeightedBound
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityOverlapSharpRate

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityDerivative

/-!
# The Shcherbina--Tirozzi model: weighted auxiliary cavity derivatives

For each interior path time, split off a fixed part of the thermal Gaussian. The weighted
product of the smoothed marks then controls the second derivative in terms of an unmarked
moment on the original path. This is a step in the proof of Theorem 3.2.14.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix NNReal Topology

namespace SpinGlasses

local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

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
    let P := (gaussianReal 0 r).prod
      ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
    let γ := gaussianReal 0 1
    let ν := (volume : Measure (ℝ^(N + 1))).prod γ
    let E₀ (ω₀ : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) (x : ℝ^(N + 1)) :=
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t ω₀.1 u ω₀.2.1 ω₀.2.2 x
    let S (v : ℝ) (ω : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :=
      Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ *
        ((∑ i : Fin N, ω (Sum.inl i.castSucc) * p.1 i.castSucc) +
          Real.sqrt t * (ω (Sum.inl (Fin.last N)) * p.1 (Fin.last N)))) +
        Real.sqrt (1 - v) * (Real.sqrt q * ω (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
    let T := Option (Option R)
    let T' := Option (Option T)
    let U (x : ℝ) := Real.exp (u x)
    let J₀ {L : Type u} [Fintype L] (g : (L → ℝ^(N + 1)) → ℝ)
        (e : L → ℕ) (v : ℝ) : ℝ :=
      ∫ ω₀, ∫ w, ∫ σ : L → ℝ^(N + 1) × ℝ, g (fun i => (σ i).1) *
          ∏ i, iteratedDeriv (e i) U (S v w (σ i)) / U (S v w (σ i))
        ∂(Measure.pi fun _ : L => ν.tilted fun p => E₀ ω₀ p.1 + u (S v w p))
        ∂(Measure.pi fun _ : Fin (N + 1) ⊕ Unit => γ) ∂P
    let C (a b : T') (σ : T' → ℝ^(N + 1)) :=
      ((N : ℝ) + 1)⁻¹ * ((∑ i : Fin N, σ a i.castSucc * σ b i.castSucc) +
        t * (σ a (Fin.last N) * σ b (Fin.last N))) - if a = b then ρ else q
    (∀ a b i j : T', J₀ (fun σ => |f (σ ∘ some ∘ some ∘ some ∘ some) * C a b σ * C i j σ|)
      (fun _ => 0) v₀ ≤ B_cov) →
    (1 - v₀) * |iteratedDeriv 2 (J₀ f d) v₀| ≤ K * B_cov := by
  obtain ⟨K_mark, hK_mark, hMarks⟩ :=
    exists_mul_prod_abs_iteratedDeriv_integral_exp_comp_add_mul_gaussianReal_div_le
      (n + 2) (by omega) D hδ₀ δ₁
  let ℓ : ℝ := (Fintype.card R : ℝ)
  let coeff := ℓ * (2 * ℓ + 1) * ((ℓ + 2) * (2 * (ℓ + 2) + 1))
  let K_pow := K_mark ^ (Fintype.card R + 4)
  refine ⟨2 * (coeff * K_pow), by
    dsimp only [coeff, ℓ, K_pow]
    positivity, ?_⟩
  intro N M κ h hκ r rBar hrr t ht₀ ht₁ u hu₀ hud huD f hf C_f m hfb d hd q ρ hq hδ v₀ hv₀
    B_cov P γ ν E₀ S T T' U J₀ C hCov
  have hu : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hDu (x : ℝ) : |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huD 1 le_rfl (by omega) x
  have huM : Measurable u := hu.continuous.measurable
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hDu 0)
  have hδ_pos : 0 < ρ - q := hδ₀.trans_le hδ.1
  have hqρ : q ≤ ρ := sub_nonneg.mp hδ_pos.le
  let A := (1 + v₀) / 2
  have hA : 0 < A := by dsimp only [A]; linarith [hv₀.1]
  have hAv : v₀ < A := by dsimp only [A]; linarith [hv₀.2]
  have hA₁ : A < 1 := by dsimp only [A]; linarith [hv₀.2]
  let w₀ := v₀ / A
  have hw₀ : w₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hv₀.1 hA, (div_lt_one hA).2 hAv⟩
  have hvw : A * w₀ = v₀ := by
    dsimp only [w₀]
    field_simp [hA.ne']
  let b := Real.sqrt ((1 - A) * (ρ - q))
  have hb : 0 < b := Real.sqrt_pos.2 (mul_pos (sub_pos.2 hA₁) hδ_pos)
  let W (x : ℝ) := ∫ z, Real.exp (u (x + b * z)) ∂γ
  obtain ⟨B, hB, hReg⟩ :=
    exists_differentiable_iteratedDeriv_and_abs_div_le_gaussian_smoothing
      (n + 2) (by omega) D hb.ne'
  obtain ⟨hW, hWd, hQb⟩ := hReg u hu₀ hud huD
  let s := Real.sqrt (1 - A) * Real.sqrt q
  let X (x : ℝ^(N + 1)) (i : Fin (N + 1)) :=
    (Real.sqrt (N + 1))⁻¹ * ((if i = Fin.last N then Real.sqrt t else 1) * x i)
  let X' (x : ℝ^(N + 1)) : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ :=
    Sum.elim (Real.sqrt A • Sum.elim (X x) (0 : Unit → ℝ)) ![s, 0]
  let Y' : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ :=
    Sum.elim (Real.sqrt A • Sum.elim (0 : Fin (N + 1) → ℝ) (fun _ => Real.sqrt q)) ![0, s]
  have hField := auxCavity_split_field_coefficients N ht₀ ht₁ hq hqρ hA.le hA₁.le
  obtain ⟨hOrth, hScaled, hXm, hXb⟩ := hField
  let S' (v : ℝ) (ω : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ) (p : ℝ^(N + 1) × ℝ) :=
    Real.sqrt v * (X' p.1 ⬝ᵥ ω) +
      Real.sqrt (1 - v) * (Y' ⬝ᵥ ω + Real.sqrt (A * (ρ - q)) * p.2)
  let J {L : Type u} [Fintype L] (g : (L → ℝ^(N + 1)) → ℝ) (e : L → ℕ) (v : ℝ) : ℝ :=
    ∫ ω₀, ∫ w, ∫ σ : L → ℝ^(N + 1) × ℝ, g (fun i => (σ i).1) *
        ∏ i, iteratedDeriv (e i) W (S' v w (σ i)) / W (S' v w (σ i))
      ∂(Measure.pi fun _ : L => ν.tilted fun p => E₀ ω₀ p.1 + Real.log (W (S' v w p)))
      ∂(Measure.pi fun _ : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 => γ) ∂P
  have hsplit {L : Type u} [Fintype L] {g : (L → ℝ^(N + 1)) → ℝ} (hg : Measurable g)
      {D_g : ℝ} {m_g : ℕ} (hgb : ∀ σ, |g σ| ≤ D_g * ∏ i, (1 + ‖σ i‖) ^ m_g)
      (e : L → ℕ) (he : ∀ i, e i ≤ n + 2) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
      J₀ g e (A * w) = J g e w :=
    integral_integral_pi_shcherbinaTirozziAuxCavity_iteratedDeriv_exp_div_eq_split
      (M := M) (h := h) hκ r hrr ht₀ ht₁ huM hu₀ hg hgb hud huD e he hqρ hA.le hA₁ hw.1 hw.2
  have hlocal : J₀ f d =ᶠ[𝓝 v₀] fun v => J f d (A⁻¹ * v) := by
    filter_upwards [Ioo_mem_nhds hv₀.1 hAv] with v hv
    have he (i : R) : d i ≤ n + 2 := by
      exact ((Finset.single_le_sum (fun j _ => Nat.zero_le (d j))
        (Finset.mem_univ i)).trans hd).trans (by omega)
    have hw : A⁻¹ * v ∈ Icc (0 : ℝ) 1 := by
      rw [← div_eq_inv_mul]
      exact ⟨div_nonneg hv.1.le hA.le, (div_le_one hA).2 hv.2.le⟩
    have hAv' : A * (A⁻¹ * v) = v := by rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
    simpa only [hAv'] using hsplit hf hfb d he hw
  have hJmul {L : Type u} [Fintype L] (f : (L → ℝ^(N + 1)) → ℝ)
      (e : L → ℕ) (k v : ℝ) : J₀ (fun σ => k * f σ) e v = k * J₀ f e v := by
    dsimp only [J₀]
    simp_rw [mul_assoc, integral_const_mul]
  clear_value J₀
  let C' {L : Type u} [DecidableEq L] (a b : L) (σ : L → ℝ^(N + 1)) :=
    X' (σ a) ⬝ᵥ X' (σ b) - (Y' ⬝ᵥ Y' + if a = b then Real.sqrt (A * (ρ - q)) ^ 2 else 0)
  let e (j : T) : T' := some (some j)
  let F (a b : T) (i j : T') (σ : T' → ℝ^(N + 1)) :=
    f (σ ∘ some ∘ some ∘ some ∘ some) * C' a b (σ ∘ e) * C' i j σ
  have hCov' (a b : T) (i j : T') :
      J (fun σ => |F a b i j σ|) (fun _ => 0) w₀ ≤ A ^ 2 * B_cov := by
    have he : Function.Injective e :=
      (Option.some_injective (Option T)).comp (Option.some_injective T)
    have hCov₀ {L : Type u} [DecidableEq L] (a b : L) : Measurable (C' a b) := by
      exact (Finset.measurable_sum _ fun k _ => ((hXm k).comp (measurable_pi_apply a)).mul
        ((hXm k).comp (measurable_pi_apply b))).sub_const _
    have hFm (g : R → T') : Measurable (fun σ : T' → ℝ^(N + 1) => f (σ ∘ g)) :=
      hf.comp (measurable_pi_iff.2 fun j => measurable_pi_apply (g j))
    let g (j : R) : T' := some (some (some (some j)))
    have hg : Function.Injective g :=
      he.comp ((Option.some_injective (Option R)).comp (Option.some_injective R))
    have hM : Measurable (fun σ => |F a b i j σ|) :=
      continuous_abs.measurable.comp (((hFm g).mul
        ((hCov₀ a b).comp (measurable_pi_iff.2 fun k => measurable_pi_apply (e k)))).mul
        (hCov₀ i j))
    let C_b : ℝ := (∑ _ : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2, |1 + Real.sqrt q| ^ 2) +
      (∑ k, Y' k ^ 2) + (Real.sqrt (A * (ρ - q))) ^ 2
    have hC {L : Type u} [Fintype L] [DecidableEq L] (a b : L) (σ : L → ℝ^(N + 1)) :
        |C' a b σ| ≤ C_b * ∏ k, (1 + ‖σ k‖) ^ (2 * 1) :=
      abs_dotProduct_sub_dotProduct_add_le_mul_prod_one_add_norm_pow (Y := Y') hXb
        (s := if a = b then Real.sqrt (A * (ρ - q)) ^ 2 else 0)
        (by split <;> simp) a b σ
    have hG (σ : T' → ℝ^(N + 1)) :
        |F a b i j σ| ≤ (|C_f| * |C_b|) * C_b * ∏ k, (1 + ‖σ k‖) ^ (m + 2 * 1 + 2 * 1) := by
      apply abs_mul_le_mul_prod_one_add_norm_pow _ (hC i j σ)
      exact abs_mul_le_mul_prod_one_add_norm_pow
        (abs_comp_le_prod_of_injective hfb (g := id) (fun _ => le_rfl) hg σ)
        (abs_comp_le_prod_of_injective (hC a b) (g := id) (fun _ => le_rfl) he σ)
    have hTransport := hsplit hM (fun σ => by simpa only [abs_abs] using hG σ)
      (fun _ => 0) (fun _ => Nat.zero_le _) (Ioo_subset_Icc_self hw₀)
    rw [← hTransport, hvw]
    have hAbs (σ : T' → ℝ^(N + 1)) :
        |F a b i j σ| = A ^ 2 * |f (σ ∘ g) * C (e a) (e b) σ * C i j σ| := by
      have ha : C' a b (σ ∘ e) = A * C (e a) (e b) σ := by
        have hk := hScaled (σ (e a)) (σ (e b)) (a = b)
        dsimp only [C', C, Function.comp_apply]
        simpa only [he.eq_iff] using hk
      have hi : C' i j σ = A * C i j σ := hScaled (σ i) (σ j) (i = j)
      dsimp only [F]
      simp only [ha, hi, abs_mul, abs_of_nonneg hA.le]
      change |f (σ ∘ g)| * (A * |C (e a) (e b) σ|) * (A * |C i j σ|) =
        A ^ 2 * (|f (σ ∘ g)| * |C (e a) (e b) σ| * |C i j σ|)
      ring
    rw [show (fun σ => |F a b i j σ|) =
      (fun σ => A ^ 2 * |f (σ ∘ g) * C (e a) (e b) σ * C i j σ|) from funext hAbs, hJmul]
    exact mul_le_mul_of_nonneg_left (hCov (e a) (e b) i j) (sq_nonneg A)
  have hB₀ : ∀ d : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)),
      0 ≤ |h| * (∑ i, |d.2.2 i|) + |d.1| := fun d =>
    add_nonneg (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (abs_nonneg _)
  have hK_pow : K_pow = K_mark ^ Fintype.card T' := by
    dsimp only [K_pow, T', T]
    simp only [Fintype.card_option]
  have hWeighted := mul_abs_iteratedDeriv_two_integral_integral_pi_tilted_prod_gaussianReal_sqrt_le
    (volume : Measure (ℝ^(N + 1))) P hκ hB₀
    (integrable_cavity_confinement_pow κ h r hrr u hD₀) (measurable_cavity_exponent huM t)
    (fun d σ => neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr ht₀ ht₁ hu₀ d.2.1 d.2.2 σ)
    (fun d _ hσ => le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one κ h d.1 hrr ht₀ ht₁ hu
      hDu d.2.1 d.2.2 hσ)
    X' Y' hXm hXb hOrth (Real.sqrt (A * (ρ - q)))
    (W := W) (fun x => (hW x).1) (fun x => (hW x).2.trans_eq Real.exp_zero)
    hWd hB hQb d hd hf hfb hw₀
    (s := 1 - A) (B_mark := K_pow) (B_cov := A ^ 2 * B_cov) (sub_nonneg.2 hA₁.le)
  have hMarks_here (e : T' → ℕ) (he : ∑ i, e i ≤ n + 2 + 2) (x : T' → ℝ) :
      (1 - A) * ∏ i, |iteratedDeriv (e i) W (x i) / W (x i)| ≤ K_pow := by
    rw [hK_pow]
    exact hMarks u ⟨0, hu₀⟩ hud huD (ρ - q) hδ (1 - A) ⟨sub_nonneg.2 hA₁.le, by linarith⟩
      Finset.univ e x he
  have hWBound : (1 - A) * |iteratedDeriv 2 (J f d) w₀| ≤
      coeff * (K_pow * (A ^ 2 * B_cov)) := hWeighted hMarks_here hCov'
  have hDeriv : iteratedDeriv 2 (J₀ f d) v₀ =
      A⁻¹ ^ 2 * iteratedDeriv 2 (J f d) w₀ := by
    rw [hlocal.iteratedDeriv_eq 2, iteratedDeriv_comp_mul_left]
    dsimp only [w₀]
    rw [smul_eq_mul, ← div_eq_inv_mul]
  have hA₂ : 0 ≤ A⁻¹ ^ 2 := sq_nonneg _
  have hCancel : A⁻¹ ^ 2 * (A ^ 2 * B_cov) = B_cov := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hA.ne', one_pow, one_mul]
  rw [hDeriv, abs_mul, abs_of_nonneg hA₂]
  have heq : 1 - v₀ = 2 * (1 - A) := by dsimp only [A]; ring
  rw [heq]
  calc
    _ = (2 * A⁻¹ ^ 2) * ((1 - A) * |iteratedDeriv 2 (J f d) w₀|) := by ring
    _ ≤ (2 * A⁻¹ ^ 2) * (coeff * (K_pow * (A ^ 2 * B_cov))) :=
      mul_le_mul_of_nonneg_left hWBound (by positivity)
    _ = _ := by
      calc
        _ = (2 * (coeff * K_pow)) * (A⁻¹ ^ 2 * (A ^ 2 * B_cov)) := by ring
        _ = _ := by rw [hCancel]

private theorem abs_mul_last_le_prod_one_add_norm_pow {L : Type u} [Fintype L] {N : ℕ}
    (x : L → ℝ^(N + 1)) (i j : L) :
    |x i (Fin.last N) * x j (Fin.last N)| ≤ 1 * ∏ k, (1 + ‖x k‖) ^ 2 := by
  have hb (k : L) : |x k (Fin.last N)| ≤ 1 * ∏ l, (1 + ‖x l‖) ^ 1 := by
    rw [one_mul]
    exact (PiLp.norm_apply_le (x k) (Fin.last N)).trans
      ((by simp : ‖x k‖ ≤ (1 + ‖x k‖) ^ 1).trans (one_add_norm_pow_le_prod x 1 k))
  simpa only [one_mul] using abs_mul_le_mul_prod_one_add_norm_pow (hb i) (hb j)

/-- The unmarked moment of a last-spin pair times two centered truncated overlaps is of
order the inverse spin count on the auxiliary path, in the old-row and shared-field variables. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_abs_mul_last_pair_mul_overlap_mul_le
    {R : Type u} [Fintype R] [DecidableEq R] (κ₀ h₀ D B_r B_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {N M : ℕ} {κ h : ℝ}, κ₀ ≤ κ → |h| ≤ h₀ →
    ∀ (r : ℝ≥0) {rBar : ℝ}, rBar ≤ r → (r : ℝ) ≤ B_r → (r : ℝ) - rBar ≤ B_diff →
    ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
    ∀ {u : ℝ → ℝ}, ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
    Differentiable ℝ u → Differentiable ℝ (deriv u) →
    (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
    ∀ (a b i j k l : R),
    let P_full := (Measure.pi fun _ : Fin (M + 1) =>
      Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    let G_full (p : (Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
      (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziHamiltonian κ h u p.1 p.2 x
    let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
    let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ x, x i ∂(G_full p)) ^ 2 ∂P_full
    ∀ {v₀ : ℝ}, v₀ ∈ Icc (0 : ℝ) 1 →
    let P := (gaussianReal 0 r).prod
      ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
    let γ := gaussianReal 0 1
    let ν := (volume : Measure (ℝ^(N + 1))).prod γ
    let E₀ (ω₀ : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) (x : ℝ^(N + 1)) :=
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t ω₀.1 u ω₀.2.1 ω₀.2.2 x
    let S (v : ℝ) (ω : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :=
      Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ *
        ((∑ i : Fin N, ω (Sum.inl i.castSucc) * p.1 i.castSucc) +
          Real.sqrt t * (ω (Sum.inl (Fin.last N)) * p.1 (Fin.last N)))) +
        Real.sqrt (1 - v) * (Real.sqrt q * ω (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
    let C (i j : R) (σ : R → ℝ^(N + 1)) :=
      ((N : ℝ) + 1)⁻¹ * ((∑ k : Fin N, σ i k.castSucc * σ j k.castSucc) +
        t * (σ i (Fin.last N) * σ j (Fin.last N))) - if i = j then ρ else q
    (∫ ω₀, ∫ w, ∫ σ : R → ℝ^(N + 1) × ℝ,
        |((σ a).1 (Fin.last N) * (σ b).1 (Fin.last N)) *
          C i j (fun z => (σ z).1) * C k l (fun z => (σ z).1)|
        ∂(Measure.pi fun _ : R => ν.tilted fun p => E₀ ω₀ p.1 + u (S v₀ w p))
        ∂(Measure.pi fun _ : Fin (N + 1) ⊕ Unit => γ) ∂P) ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨Q, _, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  obtain ⟨K_cov, hK_cov, hmoment⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_abs_mul_truncated_overlap_mul_le (J := R)
      κ₀ h₀ D Q B_r B_diff Q hκ₀
  obtain ⟨K_y, hK_y, hlast⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_last_pair_sq_le κ₀ h₀ D B_r hκ₀
  refine ⟨K_cov * Real.sqrt K_y, by positivity, ?_⟩
  intro N M κ h hκ hh r rBar hrr hr hdiff t ht hM hN u hconc hu₀ huD₀ hu1 hu2 hDu hD₂ a b i j k l
    P_full G_full ρ q v₀ hv P γ ν E₀ S C
  have hκpos := hκ₀.trans_le hκ
  have hgrow (x : ℝ) : -D * (1 + |x|) ≤ u x := by
    have h := abs_sub_le_mul_abs_sub_of_abs_deriv_le hu1 hDu x 0
    rw [sub_zero] at h
    linarith [neg_le_of_abs_le h]
  obtain ⟨hq, hqρ, hρQ, -⟩ := hphys N (M + 1) κ h D u hκ hh hM hconc hu₀ hgrow hu1 hu2 hDu hD₂
  let F (σ : R → ℝ^(N + 1) × ℝ) := (σ a).1 (Fin.last N) * (σ b).1 (Fin.last N)
  have hcoord (j : R) : Measurable (fun σ : R → ℝ^(N + 1) × ℝ => (σ j).1 (Fin.last N)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).measurable.comp
      (measurable_fst.comp (measurable_pi_apply j))
  have hFm : Measurable F := (hcoord a).mul (hcoord b)
  have hF_b (σ : R → ℝ^(N + 1) × ℝ) :
      |F σ| ≤ 1 * ∏ k, (1 + ‖σ k‖) ^ 2 := by
    simpa only [abs_one, id_eq] using abs_comp_le_prod_of_injective
      (fun τ => abs_mul_last_le_prod_one_add_norm_pow (N := N) τ a b)
      (g := Prod.fst) norm_fst_le Function.injective_id σ
  obtain ⟨X, Y, -, -, -, hYY, hXX, hXm, hXb, -, -⟩ :=
    exists_auxCavity_field_coefficients N ht.1 ht.2 q
  let C_growth := (∑ _ : Fin (N + 1) ⊕ Unit, |(1 : ℝ)| ^ 2) + (∑ k, Y k ^ 2) + |ρ - q|
  have hC_eq (i j : R) (σ : R → ℝ^(N + 1)) :
      C i j σ = X (σ i) ⬝ᵥ X (σ j) - (Y ⬝ᵥ Y + (if i = j then ρ - q else 0)) := by
    rw [hXX, hYY, Real.mul_self_sqrt hq]
    dsimp only [C]
    split <;> ring
  have hC_b (i j : R) (σ : R → ℝ^(N + 1) × ℝ) :
      |C i j (fun k => (σ k).1)| ≤ C_growth * ∏ k, (1 + ‖σ k‖) ^ 2 := by
    have hs : |(if i = j then ρ - q else 0 : ℝ)| ≤ |ρ - q| := by split <;> simp
    have hb (τ : R → ℝ^(N + 1)) : |C i j τ| ≤ C_growth * ∏ k, (1 + ‖τ k‖) ^ 2 := by
      rw [hC_eq]
      exact abs_dotProduct_sub_dotProduct_add_le_mul_prod_one_add_norm_pow (Y := Y) hXb hs i j τ
    have hpos : 0 ≤ C_growth := by dsimp only [C_growth]; positivity
    simpa only [abs_of_nonneg hpos, id_eq] using
      abs_comp_le_prod_of_injective hb (g := Prod.fst) norm_fst_le Function.injective_id σ
  have hCm (i j : R) : Measurable (fun σ : R → ℝ^(N + 1) × ℝ => C i j (fun k => (σ k).1)) := by
    simp_rw [hC_eq, dotProduct]
    exact (Finset.measurable_sum _ fun k _ =>
      ((hXm k).comp (measurable_fst.comp (measurable_pi_apply i))).mul
        ((hXm k).comp (measurable_fst.comp (measurable_pi_apply j)))).sub_const _
  obtain ⟨hYLp, hYi, hYb⟩ := hlast (J := R) N M κ h t v₀ q ρ rBar r u D a b
    hκ hh ht hv hrr hr (Nat.le_succ M |>.trans hM) hconc hu₀ hu1 hu2 hDu hD₂
  have hc (i j : R) := integral_integral_pi_overlap_shcherbinaTirozziCavity_one
    (N := N) (M := M + 1) (h := h) (r := (r : ℝ)) (rBar := rBar)
    hκpos hu1.continuous.measurable hu₀ i j P_full (gaussianReal 0 r)
  have hcb (i j : R) : |(if i = j then ρ else q)| ≤ Q := by
    split
    · rw [abs_of_nonneg (hq.trans hqρ)]
      exact hρQ
    · rw [abs_of_nonneg hq]
      exact hqρ.trans hρQ
  have hmoment' := hmoment N M κ h t v₀ q ρ rBar r u i j k l hκ hh ht hv
    hq hqρ hρQ hrr hr hdiff hM hN hconc hu₀ hu1 hu2 hDu hD₂ huD₀
  have hc₁ := hc i j
  have hc₂ := hc k l
  dsimp only at hmoment' hc₁ hc₂
  rw [hc₁, hc₂] at hmoment'
  have hb := (hmoment' (hcb i j) (hcb k l) (F := F) hFm hYLp hYi).2
  clear hmoment hmoment' hphys hc hc₁ hc₂ hlast hYLp hYi
  let g (σ : R → ℝ^(N + 1) × ℝ) :=
    |F σ * C i j (fun z => (σ z).1) * C k l (fun z => (σ z).1)|
  have hgm : Measurable g :=
    continuous_abs.measurable.comp ((hFm.mul (hCm i j)).mul (hCm k l))
  have hgb (_ : Fin (N + 1) ⊕ Unit → ℝ) (σ : R → ℝ^(N + 1) × ℝ) :
      |g σ| ≤ (1 * C_growth * C_growth) * ∏ z, (1 + ‖σ z‖) ^ 6 := by
    dsimp only [g]
    rw [abs_abs]
    exact abs_mul_le_mul_prod_one_add_norm_pow (σ := σ) (m := 4) (n := 2)
      (abs_mul_le_mul_prod_one_add_norm_pow (σ := σ) (hF_b σ) (hC_b i j σ)) (hC_b k l σ)
  have hi := integrable_shcherbinaTirozziAuxCavity_shared (N := N) (M := M) (h := h)
    hκpos r hrr ht.1 ht.2 hv.1 hv.2 q ρ hu1 hu₀ hDu
    (G_obs := fun _ σ => g σ) (hgm.comp measurable_snd) hgb
  have htransport := integral_shcherbinaTirozziAuxCavity_eq_shared (N := N) (M := M) (h := h)
    r rBar t v₀ q ρ u (fun _ σ => g σ) hi
  change (∫ ω₀, ∫ w, ∫ σ, g σ ∂(Measure.pi fun _ : R => ν.tilted
    fun p => E₀ ω₀ p.1 + u (S v₀ w p))
    ∂(Measure.pi fun _ : Fin (N + 1) ⊕ Unit => γ) ∂P) ≤ _
  rw [htransport]
  exact hb.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hYb)
    (by positivity)).trans_eq (by ring))

/-- The weighted second derivative for a last-spin pair at the physical overlaps.
The marks may have any initial total order at most two. -/
theorem exists_mul_abs_iteratedDeriv_two_shcherbinaTirozziAuxCavity_last_pair_le
    {R : Type u} [Fintype R] (κ₀ h₀ D B_r B_diff : ℝ)
    (hκ₀ : 0 < κ₀) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {N M : ℕ} {κ h : ℝ}, κ₀ ≤ κ → |h| ≤ h₀ →
    ∀ (r : ℝ≥0) {rBar : ℝ}, rBar ≤ r → (r : ℝ) ≤ B_r → (r : ℝ) - rBar ≤ B_diff →
    ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
    ∀ {u : ℝ → ℝ}, ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
    (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
    (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
    ∀ (a b : R) (d : R → ℕ), (∑ i, d i ≤ 2) →
    let P_full := (Measure.pi fun _ : Fin (M + 1) =>
      Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    let G_full (p : (Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
      (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziHamiltonian κ h u p.1 p.2 x
    let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
    let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ x, x i ∂(G_full p)) ^ 2 ∂P_full
    δ₀ ≤ ρ - q →
    ∀ {v₀ : ℝ}, v₀ ∈ Ioo (0 : ℝ) 1 →
    let P := (gaussianReal 0 r).prod
      ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
    let γ := gaussianReal 0 1
    let ν := (volume : Measure (ℝ^(N + 1))).prod γ
    let E₀ (ω₀ : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) (x : ℝ^(N + 1)) :=
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t ω₀.1 u ω₀.2.1 ω₀.2.2 x
    let S (v : ℝ) (ω : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :=
      Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ *
        ((∑ i : Fin N, ω (Sum.inl i.castSucc) * p.1 i.castSucc) +
          Real.sqrt t * (ω (Sum.inl (Fin.last N)) * p.1 (Fin.last N)))) +
        Real.sqrt (1 - v) * (Real.sqrt q * ω (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
    let U (x : ℝ) := Real.exp (u x)
    let J₀ {L : Type u} [Fintype L] (g : (L → ℝ^(N + 1)) → ℝ)
        (e : L → ℕ) (v : ℝ) : ℝ :=
      ∫ ω₀, ∫ w, ∫ σ : L → ℝ^(N + 1) × ℝ, g (fun i => (σ i).1) *
          ∏ i, iteratedDeriv (e i) U (S v w (σ i)) / U (S v w (σ i))
        ∂(Measure.pi fun _ : L => ν.tilted fun p => E₀ ω₀ p.1 + u (S v w p))
        ∂(Measure.pi fun _ : Fin (N + 1) ⊕ Unit => γ) ∂P
    let f (σ : R → ℝ^(N + 1)) := σ a (Fin.last N) * σ b (Fin.last N)
    (1 - v₀) * |iteratedDeriv 2 (J₀ f d) v₀| ≤ K / ((N : ℝ) + 1) := by
  classical
  obtain ⟨Q, _, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  let T := Option (Option (Option (Option R)))
  obtain ⟨K_cov, hK_cov, hmoment⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_abs_mul_last_pair_mul_overlap_mul_le
      (R := T) κ₀ h₀ D B_r B_diff hκ₀
  obtain ⟨K_w, hK_w, hweighted⟩ :=
    exists_mul_abs_iteratedDeriv_two_shcherbinaTirozziAuxCavity_le (R := R) 2 D hδ₀ Q
  refine ⟨K_w * K_cov, by positivity, ?_⟩
  intro N M κ h hκ hh r rBar hrr hr hdiff t ht hM hN u hconc hu₀ huD₀ hud huD a b d hd
    P_full G_full ρ q hδ v₀ hv₀ P γ ν E₀ S U J₀ f
  have hκpos := hκ₀.trans_le hκ
  have hu1 : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hu2 : Differentiable ℝ (deriv u) := by
    simpa only [iteratedDeriv_one] using hud 1 (by omega)
  have hDu : ∀ x, |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huD 1 le_rfl (by omega)
  have hD₂ : ∀ x, |deriv (deriv u) x| ≤ D := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using huD 2 (by omega) (by omega)
  have hgrow (x : ℝ) : -D * (1 + |x|) ≤ u x := by
    have h := abs_sub_le_mul_abs_sub_of_abs_deriv_le hu1 hDu x 0
    rw [sub_zero] at h
    linarith [neg_le_of_abs_le h]
  obtain ⟨hq, hqρ, hρQ, -⟩ := hphys N (M + 1) κ h D u hκ hh hM hconc hu₀ hgrow hu1 hu2 hDu hD₂
  have hgap : ρ - q ∈ Icc δ₀ Q := ⟨hδ, (sub_le_self _ hq).trans hρQ⟩
  have hv := Ioo_subset_Icc_self hv₀
  let e (i : R) : T := some (some (some (some i)))
  let C (i j : T) (σ : T → ℝ^(N + 1)) :=
    ((N : ℝ) + 1)⁻¹ * ((∑ k : Fin N, σ i k.castSucc * σ j k.castSucc) +
      t * (σ i (Fin.last N) * σ j (Fin.last N))) - if i = j then ρ else q
  have hlast_coord : Measurable (fun x : ℝ^(N + 1) => x (Fin.last N)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).measurable
  have hfm : Measurable f :=
    (hlast_coord.comp (measurable_pi_apply a)).mul (hlast_coord.comp (measurable_pi_apply b))
  have hf_b (σ : R → ℝ^(N + 1)) : |f σ| ≤ 1 * ∏ k, (1 + ‖σ k‖) ^ 2 :=
    abs_mul_last_le_prod_one_add_norm_pow σ a b
  have hU (x : ℝ) : U x / U x = 1 := div_self (Real.exp_pos _).ne'
  have hCov (i j k l : T) :
      J₀ (fun σ => |f (σ ∘ e) * C i j σ * C k l σ|) (fun _ => 0) v₀ ≤
        K_cov / ((N : ℝ) + 1) := by
    simp only [J₀, iteratedDeriv_zero, hU, Finset.prod_const_one, mul_one]
    exact hmoment hκ hh r hrr hr hdiff ht hM hN hconc hu₀ huD₀ hu1 hu2 hDu hD₂ (e a) (e b)
      i j k l hv
  have hw := hweighted hκpos r hrr ht.1 ht.2 hu₀ hud huD hfm hf_b d hd hq hgap hv₀ hCov
  exact hw.trans_eq (by rw [mul_div_assoc])

end SpinGlasses
