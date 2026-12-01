/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogSmoothing
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SmoothingDerivatives
import LeanMachineLearning.ForMathlib.Probability.GibbsReplicaNormalizedMarksEndpoint
import LeanMachineLearning.ForMathlib.Probability.GibbsReplicaProdFactorization

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityDerivative

/-!
# The right derivative of the auxiliary cavity path

Split half the variance of the thermal Gaussian near zero. The smoothed marks give
the endpoint derivative and the limit of the interior derivatives.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix NNReal Topology

namespace SpinGlasses

local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

universe u

/-- The right derivative of the marked auxiliary average at zero is the interior covariance
sum evaluated at zero. The interior derivatives tend to this value. -/
theorem hasDerivWithinAt_zero_shcherbinaTirozziAuxCavity_iteratedDeriv_div
    {R : Type u} [Fintype R] [DecidableEq R] {n : ℕ} {D : ℝ}
    {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {u : ℝ → ℝ} (hu₀ : ∀ x, u x ≤ 0)
    (hud : ∀ j < n + 2, Differentiable ℝ (iteratedDeriv j u))
    (huD : ∀ j, 1 ≤ j → j ≤ n + 2 → ∀ x, |iteratedDeriv j u x| ≤ D)
    {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f)
    {C_f : ℝ} {m : ℕ} (hfb : ∀ σ, |f σ| ≤ C_f * ∏ i, (1 + ‖σ i‖) ^ m)
    (d : R → ℕ) (hd : ∀ i, d i ≤ n) {q ρ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < ρ - q) :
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
    let U (x : ℝ) := Real.exp (u x)
    let J₀ {L : Type u} [Fintype L] (g : (L → ℝ^(N + 1)) → ℝ)
        (e : L → ℕ) (v : ℝ) : ℝ :=
      ∫ ω₀, ∫ w, ∫ σ : L → ℝ^(N + 1) × ℝ, g (fun i => (σ i).1) *
          ∏ i, iteratedDeriv (e i) U (S v w (σ i)) / U (S v w (σ i))
        ∂(Measure.pi fun _ : L => ν.tilted fun p => E₀ ω₀ p.1 + u (S v w p))
        ∂(Measure.pi fun _ : Fin (N + 1) ⊕ Unit => γ) ∂P
    let C (a b : T) (σ : T → ℝ^(N + 1)) :=
      ((N : ℝ) + 1)⁻¹ * ((∑ i : Fin N, σ a i.castSucc * σ b i.castSucc) +
        t * (σ a (Fin.last N) * σ b (Fin.last N))) - if a = b then ρ else q
    let nR := (Fintype.card R : ℝ)
    let coeff (a b : T) : ℝ :=
      match a, b with
      | some (some _), some (some _) => 1
      | some (some _), some none | some none, some (some _) | some none, some none => -nR
      | none, some none => nR * (nR + 1)
      | _, _ => 0
    let δ (a b i : T) := Option.elim' 0 (Option.elim' 0 d) i +
      (if i = a then 1 else 0) + (if i = b then 1 else 0)
    let D₀ (v : ℝ) := (1 / 2) * ∑ a : T, ∑ b : T, coeff a b *
      J₀ (fun σ => f (σ ∘ some ∘ some) * C a b σ) (δ a b) v
    HasDerivWithinAt (J₀ f d) (D₀ 0) (Ici 0) 0 ∧
      Tendsto (deriv (J₀ f d)) (𝓝[>] 0) (𝓝 (D₀ 0)) := by
  intro P γ ν E₀ S T U J₀ C nR coeff δ D₀
  have hu : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hDu (x : ℝ) : |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huD 1 le_rfl (by omega) x
  have huM : Measurable u := hu.continuous.measurable
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hDu 0)
  have hqρ : q ≤ ρ := sub_nonneg.mp hδ.le
  let A : ℝ := 1 / 2
  have hA : 0 < A := by norm_num [A]
  have hA₁ : A < 1 := by norm_num [A]
  let b := Real.sqrt ((1 - A) * (ρ - q))
  have hb : 0 < b := Real.sqrt_pos.2 (mul_pos (by norm_num [A]) hδ)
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
  have hJmul {L : Type u} [Fintype L] (f : (L → ℝ^(N + 1)) → ℝ)
      (e : L → ℕ) (k v : ℝ) : J₀ (fun σ => k * f σ) e v = k * J₀ f e v := by
    dsimp only [J₀]
    simp_rw [mul_assoc, integral_const_mul]
  let C' {L : Type u} [DecidableEq L] (a b : L) (σ : L → ℝ^(N + 1)) :=
    X' (σ a) ⬝ᵥ X' (σ b) - (Y' ⬝ᵥ Y' + if a = b then Real.sqrt (A * (ρ - q)) ^ 2 else 0)
  have hB₀ : ∀ d : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)),
      0 ≤ |h| * (∑ i, |d.2.2 i|) + |d.1| := fun d =>
    add_nonneg (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (abs_nonneg _)
  let D' (v : ℝ) := (1 / 2) * ∑ a : T, ∑ b : T, coeff a b *
    J (fun σ => f (σ ∘ some ∘ some) * C' a b σ) (δ a b) v
  have hEndpoint :=
    hasDerivWithinAt_zero_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div
      (volume : Measure (ℝ^(N + 1))) P hκ hB₀
      (integrable_cavity_confinement_pow κ h r hrr u hD₀) (measurable_cavity_exponent huM t)
      (fun d σ => neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr ht₀ ht₁ hu₀ d.2.1 d.2.2 σ)
      (fun d _ hσ => le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one κ h d.1 hrr ht₀ ht₁ hu
        hDu d.2.1 d.2.2 hσ)
      X' Y' hXm hXb hOrth (Real.sqrt (A * (ρ - q)))
      (W := W) (fun x => (hW x).1) (fun x => (hW x).2.trans_eq Real.exp_zero)
      (fun j hj => hWd j (by omega)) hB (fun j hj => hQb j (by omega))
      d hd hf hfb ((hWd (n + 2) (by omega)).continuous)
  change HasDerivWithinAt (J f d) (D' 0) (Ici 0) 0 ∧
    Tendsto (deriv (J f d)) (𝓝[>] 0) (𝓝 (D' 0)) at hEndpoint
  have hterm (a b : T) :
      J (fun σ => f (σ ∘ some ∘ some) * C' a b σ) (δ a b) 0 =
        A * J₀ (fun σ => f (σ ∘ some ∘ some) * C a b σ) (δ a b) 0 := by
    let F (σ : T → ℝ^(N + 1)) := f (σ ∘ some ∘ some) * C' a b σ
    have hFm : Measurable F :=
      (hf.comp (measurable_pi_iff.2 fun i => measurable_pi_apply (some (some i)))).mul
        ((Finset.measurable_sum _ fun k _ => ((hXm k).comp (measurable_pi_apply a)).mul
          ((hXm k).comp (measurable_pi_apply b))).sub_const _)
    have he : Function.Injective (fun i : R => (some (some i) : T)) :=
      (Option.some_injective (Option R)).comp (Option.some_injective R)
    let B_C : ℝ := (∑ _ : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2, |1 + Real.sqrt q| ^ 2) +
      (∑ k, Y' k ^ 2) + Real.sqrt (A * (ρ - q)) ^ 2
    have hC_b (σ : T → ℝ^(N + 1)) : |C' a b σ| ≤ B_C * ∏ j, (1 + ‖σ j‖) ^ (2 * 1) :=
      abs_dotProduct_sub_dotProduct_add_le_mul_prod_one_add_norm_pow (Y := Y') hXb
        (s := if a = b then Real.sqrt (A * (ρ - q)) ^ 2 else 0)
        (by split <;> simp) a b σ
    have hFb (σ : T → ℝ^(N + 1)) :
        |F σ| ≤ |C_f| * B_C * ∏ i, (1 + ‖σ i‖) ^ (m + 2 * 1) :=
      abs_mul_le_mul_prod_one_add_norm_pow
        (abs_comp_le_prod_of_injective hfb (g := id) (fun _ => le_rfl) he σ) (hC_b σ)
    have horder (i : T) : δ a b i ≤ n + 2 := by
      have hi : Option.elim' 0 (Option.elim' 0 d) i ≤ n := by
        rcases i with _ | (_ | i)
        · exact Nat.zero_le _
        · exact Nat.zero_le _
        · exact hd _
      dsimp only [δ]
      split <;> split <;> omega
    have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have htransport := hsplit hFm hFb (δ a b) horder hzero
    rw [mul_zero] at htransport
    change J F (δ a b) 0 = _
    rw [← htransport]
    have hF : F = fun σ => A * (f (σ ∘ some ∘ some) * C a b σ) := by
      funext σ
      have hscale : C' a b σ = A * C a b σ := hScaled (σ a) (σ b) (a = b)
      dsimp only [F]
      rw [hscale]
      ring
    rw [hF]
    exact hJmul (fun σ => f (σ ∘ some ∘ some) * C a b σ) (δ a b) A 0
  have hValue : D' 0 = A * D₀ 0 := by
    dsimp only [D', D₀]
    have hComm (a b : T) (x : ℝ) : coeff a b * (A * x) = A * (coeff a b * x) :=
      mul_left_comm _ _ _
    simp_rw [hterm, hComm, ← Finset.mul_sum]
    exact mul_left_comm _ _ _
  let L (v : ℝ) := A⁻¹ * v
  have hL (v : ℝ) : HasDerivAt L A⁻¹ v := by
    simpa only [L, id_eq, mul_one] using (hasDerivAt_id v).const_mul A⁻¹
  have hL0 : L 0 = 0 := mul_zero _
  have hL_mem (v : ℝ) (hv : v ∈ Ico (0 : ℝ) A) : L v ∈ Icc (0 : ℝ) 1 := by
    dsimp only [L]
    rw [← div_eq_inv_mul]
    exact ⟨div_nonneg hv.1 hA.le, (div_le_one hA).2 hv.2.le⟩
  have hEq (v : ℝ) (hv : v ∈ Ico (0 : ℝ) A) : J₀ f d v = J f d (L v) := by
    have hAv : A * L v = v := by dsimp only [L]; rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
    simpa only [hAv] using hsplit hf hfb d (fun i => (hd i).trans (by omega)) (hL_mem v hv)
  have hEqNear : J₀ f d =ᶠ[𝓝[Ici (0 : ℝ)] 0] J f d ∘ L := by
    filter_upwards [Ico_mem_nhdsGE hA] with v hv using hEq v hv
  have hCancel : D' 0 * A⁻¹ = D₀ 0 := by
    rw [hValue, mul_right_comm, mul_inv_cancel₀ hA.ne', one_mul]
  have hLmap : MapsTo L (Ici 0) (Ici 0) := fun v hv => mul_nonneg (inv_nonneg.2 hA.le) hv
  have hRight := hEndpoint.1.comp_of_eq 0 ((hL 0).hasDerivWithinAt) hLmap hL0.symm
  refine ⟨hCancel ▸ hRight.congr_of_eventuallyEq_of_mem hEqNear (by simp), ?_⟩
  have hLlim : Tendsto L (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hLT : Tendsto L (𝓝[>] (0 : ℝ)) (𝓝 (L 0)) :=
        (hL 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rwa [hL0] at hLT
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact mul_pos (inv_pos.mpr hA) hv
  have hDerivEq : deriv (J₀ f d) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun v => deriv (J f d) (L v) * A⁻¹) := by
    filter_upwards [Ioo_mem_nhdsGT hA] with v hv
    have he : J₀ f d =ᶠ[𝓝 v] J f d ∘ L := by
      filter_upwards [Ioo_mem_nhds hv.1 hv.2] with x hx using hEq x ⟨hx.1.le, hx.2⟩
    rw [he.deriv_eq]
    simpa only [L, Function.comp_def, smul_eq_mul, mul_comm] using
      (deriv_comp_mul_left A⁻¹ (J f d) v)
  rw [← hCancel]
  exact ((hEndpoint.2.comp hLlim).mul_const A⁻¹).congr' hDerivEq.symm

/-- At an interior auxiliary time with positive thermal variance, both derivatives
of the marked average exist. The smoothed path supplies the two derivatives even
when the original potential has derivatives only through order `n+2`. -/
theorem hasDerivAt_deriv_shcherbinaTirozziAuxCavity_iteratedDeriv_div
    {R : Type u} [Fintype R] {n : ℕ} {D : ℝ}
    {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {u : ℝ → ℝ} (hu₀ : ∀ x, u x ≤ 0)
    (hud : ∀ j < n + 2, Differentiable ℝ (iteratedDeriv j u))
    (huD : ∀ j, 1 ≤ j → j ≤ n + 2 → ∀ x, |iteratedDeriv j u x| ≤ D)
    {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f)
    {C_f : ℝ} {m : ℕ} (hfb : ∀ σ, |f σ| ≤ C_f * ∏ i, (1 + ‖σ i‖) ^ m)
    (d : R → ℕ) (hd : ∀ i, d i ≤ n) {q ρ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < ρ - q) {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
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
    DifferentiableAt ℝ (J₀ f d) v₀ ∧
      HasDerivAt (deriv (J₀ f d)) (iteratedDeriv 2 (J₀ f d) v₀) v₀ := by
  classical
  intro P γ ν E₀ S U J₀
  have hδ_pos := hδ
  have hu : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hDu (x : ℝ) : |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huD 1 le_rfl (by omega) x
  have huM : Measurable u := hu.continuous.measurable
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hDu 0)
  have hqρ : q ≤ ρ := sub_nonneg.mp hδ.le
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
      exact (hd i).trans (by omega)
    have hw : A⁻¹ * v ∈ Icc (0 : ℝ) 1 := by
      rw [← div_eq_inv_mul]
      exact ⟨div_nonneg hv.1.le hA.le, (div_le_one hA).2 hv.2.le⟩
    have hAv' : A * (A⁻¹ * v) = v := by rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
    simpa only [hAv'] using hsplit hf hfb d he hw
  have hB₀ : ∀ d : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)),
      0 ≤ |h| * (∑ i, |d.2.2 i|) + |d.1| := fun d =>
    add_nonneg (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (abs_nonneg _)
  have hW₁ (x : ℝ) : W x ≤ 1 := (hW x).2.trans_eq Real.exp_zero
  have hDerivAt :=
    hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div_sum
      (volume : Measure (ℝ^(N + 1))) P hκ hB₀
      (integrable_cavity_confinement_pow κ h r hrr u hD₀) (measurable_cavity_exponent huM t)
      (fun d σ => neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr ht₀ ht₁ hu₀ d.2.1 d.2.2 σ)
      (fun d _ hσ => le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one κ h d.1 hrr ht₀ ht₁ hu
        hDu d.2.1 d.2.2 hσ)
      X' Y' hXm hXb hOrth (Real.sqrt (A * (ρ - q)))
      (W := W) (fun x => (hW x).1) hW₁ (fun j hj => hWd j (by omega))
      hB (fun j hj => hQb j (by omega)) d hd hf hfb hw₀
  have hFirst : DifferentiableAt ℝ (J f d) w₀ := hDerivAt.differentiableAt
  have hSecond :=
    hasDerivAt_deriv_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div
      (volume : Measure (ℝ^(N + 1))) P hκ hB₀
      (integrable_cavity_confinement_pow κ h r hrr u hD₀) (measurable_cavity_exponent huM t)
      (fun d σ => neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr ht₀ ht₁ hu₀ d.2.1 d.2.2 σ)
      (fun d _ hσ => le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one κ h d.1 hrr ht₀ ht₁ hu
        hDu d.2.1 d.2.2 hσ)
      X' Y' hXm hXb hOrth (Real.sqrt (A * (ρ - q))) (W := W) (fun x => (hW x).1) hW₁
      hWd hB hQb d hd hf hfb hw₀
  have hDerivDiff : DifferentiableAt ℝ (deriv (J f d)) w₀ := hSecond.differentiableAt
  have hMul (v : ℝ) : HasDerivAt (fun x => A⁻¹ * x) A⁻¹ v := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id v).const_mul A⁻¹
  have hw_eq : w₀ = A⁻¹ * v₀ := div_eq_inv_mul _ _
  have hfun : DifferentiableAt ℝ (J₀ f d) v₀ :=
    ((hw_eq ▸ hFirst).comp v₀ (hMul v₀).differentiableAt).congr_of_eventuallyEq hlocal
  have harg :
      deriv (J₀ f d) =ᶠ[𝓝 v₀] fun x => A⁻¹ * deriv (J f d) (A⁻¹ * x) := by
    refine hlocal.deriv.trans (EventuallyEq.of_eq ?_)
    funext x
    simpa only [smul_eq_mul] using (deriv_comp_mul_left A⁻¹ (J f d) x)
  have hd2 : DifferentiableAt ℝ (deriv (J₀ f d)) v₀ := by
    apply DifferentiableAt.congr_of_eventuallyEq _ harg
    exact (((hw_eq ▸ hDerivDiff).comp v₀ (hMul v₀).differentiableAt)).const_mul A⁻¹
  refine ⟨hfun, ?_⟩
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact hd2.hasDerivAt

/-- At zero, a marked auxiliary cavity average separates into an old-system spin average
and a Gaussian coefficient. Polynomial bounds on the spin observable are unnecessary. -/
theorem abs_integral_shcherbinaTirozziAuxCavity_zero_mul_prod_le
    {N M : ℕ} {R : Type*} [Fintype R]
    (κ h : ℝ) (r : ℝ≥0) (rBar t q ρ : ℝ) {u : ℝ → ℝ}
    (hu : Measurable u) (hu₀ : ∀ x, u x ≤ 0)
    (ψ : R → ℝ → ℝ) (hψm : ∀ j, Measurable (ψ j)) {B : ℝ}
    (hψb : ∀ j x, |ψ j x| ≤ B) (f : (R → ℝ^(N + 1)) → ℝ) :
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
    |∫ ω₀, ∫ w, ∫ σ : R → ℝ^(N + 1) × ℝ, f (fun i => (σ i).1) *
          ∏ i, ψ i (S 0 w (σ i))
        ∂(Measure.pi fun _ : R => ν.tilted fun p => E₀ ω₀ p.1 + u (S 0 w p))
        ∂(Measure.pi fun _ : Fin (N + 1) ⊕ Unit => γ) ∂P| ≤
      B ^ Fintype.card R * |∫ ω₀, ∫ σ, f σ ∂(Measure.pi fun _ : R =>
        (volume : Measure (ℝ^(N + 1))).tilted (E₀ ω₀)) ∂P| := by
  intro P γ ν E₀ S
  let c := Real.sqrt (ρ - q)
  let θ (z ξ : ℝ) := Real.sqrt q * z + c * ξ
  let V (z ξ : ℝ) := u (θ z ξ)
  let G (z : ℝ) (ξ : R → ℝ) := ∏ i, ψ i (θ z (ξ i))
  let Z (z : ℝ) := ∫ ξ, G z ξ ∂(Measure.pi fun _ : R => γ.tilted (V z))
  have hVm : Measurable (fun p : ℝ × ℝ => V p.1 p.2) :=
    hu.comp ((measurable_fst.const_mul _).add (measurable_snd.const_mul _))
  have hGm : Measurable (fun p : ℝ × (R → ℝ) => G p.1 p.2) :=
    Finset.measurable_prod _ fun i _ => (hψm i).comp ((measurable_fst.const_mul _).add
      (((measurable_pi_apply i).comp measurable_snd).const_mul _))
  have hZm : Measurable Z := measurable_integral_pi_tilted (μ := γ) hVm hGm
  have hπ := measurePreserving_eval (fun _ : Fin (N + 1) ⊕ Unit => γ) (Sum.inr ())
  have hfact := integral_integral_integral_pi_tilted_prod_add_comp_mul P
    (volume : Measure (ℝ^(N + 1))) γ hπ E₀ V f G hZm.aestronglyMeasurable
  have hS (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :
      S 0 w p = θ (w (Sum.inr ())) p.2 := by simp only [S, θ, c, Real.sqrt_zero,
        Real.sqrt_one, zero_mul, zero_add, sub_zero, one_mul]
  simp_rw [hS]
  rw [hfact, abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hbound (z : ℝ) : |Z z| ≤ B ^ Fintype.card R := by
    have h : IsProbabilityMeasure (γ.tilted (V z)) :=
      isProbabilityMeasure_tilted (integrable_exp_comp_add_gaussianReal hu hu₀ (Real.sqrt q * z) c)
    have hb (ξ : R → ℝ) : ‖G z ξ‖ ≤ B ^ Fintype.card R := by
      rw [Real.norm_eq_abs]
      exact Finset.univ.abs_prod_le_pow_card fun i _ => hψb i (θ z (ξ i))
    simpa only [Z, Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const
        (ae_of_all (Measure.pi fun _ : R => γ.tilted (V z)) hb)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const
      (ae_of_all γ (fun z => (Real.norm_eq_abs _).trans_le (hbound z)))

end SpinGlasses
