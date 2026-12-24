/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothing
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProdFactorization

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaNormalizedMarksEndpoint
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityMarked

/-!
# The Shcherbina--Tirozzi model: derivatives of the marked auxiliary average

Split a fixed part of the thermal variance off the auxiliary path. The smoothed marks give two
derivatives at interior times, the right derivative at zero and the limit of the interior
derivatives. At time zero the thermal Gaussians separate from the spins.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix NNReal Topology

namespace SpinGlasses

local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

universe u

/-- The right derivative of the marked auxiliary average at zero is the interior covariance
sum evaluated at zero. The interior derivatives tend to this value. -/
theorem hasDerivWithinAt_zero_shcherbinaTirozziAuxCavityMarked
    {R : Type u} [Fintype R] [DecidableEq R] {n : ℕ} {D : ℝ}
    {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {u : ℝ → ℝ} (hu₀ : ∀ x, u x ≤ 0)
    (hud : ∀ j < n + 2, Differentiable ℝ (iteratedDeriv j u))
    (huD : ∀ j, 1 ≤ j → j ≤ n + 2 → ∀ x, |iteratedDeriv j u x| ≤ D)
    {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f)
    {C_f : ℝ} {m : ℕ} (hfb : ∀ σ, |f σ| ≤ C_f * ∏ i, (1 + ‖σ i‖) ^ m)
    (d : R → ℕ) (hd : ∀ i, d i ≤ n) {q ρ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < ρ - q) :
    let T := Option (Option R)
    let C (a b : T) (σ : T → ℝ^(N + 1)) :=
      ((N : ℝ) + 1)⁻¹ * ((∑ i : Fin N, σ a i.castSucc * σ b i.castSucc) +
        t * (σ a (Fin.last N) * σ b (Fin.last N))) - if a = b then ρ else q
    let δ (a b i : T) := Option.elim' 0 (Option.elim' 0 d) i +
      (if i = a then 1 else 0) + (if i = b then 1 else 0)
    let D₀ (v : ℝ) := (1 / 2) * ∑ a : T, ∑ b : T, replicaPairCoeff R a b *
      shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u
        (fun σ => f (σ ∘ some ∘ some) * C a b σ) (δ a b) v
    HasDerivWithinAt (shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u f d)
        (D₀ 0) (Ici 0) 0 ∧
      Tendsto (deriv (shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u f d))
        (𝓝[>] 0) (𝓝 (D₀ 0)) := by
  intro T C δ D₀
  have hu : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hDu (x : ℝ) : |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huD 1 le_rfl (by omega) x
  have huM : Measurable u := hu.continuous.measurable
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hDu 0)
  let A : ℝ := 1 / 2
  have hA : 0 < A := by norm_num [A]
  have hA₁ : A < 1 := by norm_num [A]
  let P := (gaussianReal 0 r).prod
    ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
  let γ := gaussianReal 0 1
  let ν := (volume : Measure (ℝ^(N + 1))).prod γ
  let E₀ (ω₀ : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) (x : ℝ^(N + 1)) :=
    -shcherbinaTirozziCavityHamiltonian κ h r rBar t ω₀.1 (fun _ => u) ω₀.2.1 ω₀.2.2 x
  let b := Real.sqrt ((1 - A) * (ρ - q))
  let W (x : ℝ) := ∫ z, Real.exp (u (x + b * z)) ∂γ
  let s := Real.sqrt (1 - A) * Real.sqrt q
  let X (x : ℝ^(N + 1)) (i : Fin (N + 1)) :=
    (Real.sqrt (N + 1))⁻¹ * ((if i = Fin.last N then Real.sqrt t else 1) * x i)
  let X' (x : ℝ^(N + 1)) : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ :=
    Sum.elim (Real.sqrt A • Sum.elim (X x) (0 : Unit → ℝ)) ![s, 0]
  let Y' : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ :=
    Sum.elim (Real.sqrt A • Sum.elim (0 : Fin (N + 1) → ℝ) (fun _ => Real.sqrt q)) ![0, s]
  let S' (v : ℝ) (ω : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ) (p : ℝ^(N + 1) × ℝ) :=
    Real.sqrt v * (X' p.1 ⬝ᵥ ω) +
      Real.sqrt (1 - v) * (Y' ⬝ᵥ ω + Real.sqrt (A * (ρ - q)) * p.2)
  let J {L : Type u} [Fintype L] (g : (L → ℝ^(N + 1)) → ℝ) (e : L → ℕ) (v : ℝ) : ℝ :=
    ∫ ω₀, ∫ w, ∫ σ : L → ℝ^(N + 1) × ℝ, g (fun i => (σ i).1) *
        ∏ i, iteratedDeriv (e i) W (S' v w (σ i)) / W (S' v w (σ i))
      ∂(Measure.pi fun _ : L => ν.tilted fun p => E₀ ω₀ p.1 + Real.log (W (S' v w p)))
      ∂(Measure.pi fun _ : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 => γ) ∂P
  let J₀ {L : Type u} [Fintype L] (g : (L → ℝ^(N + 1)) → ℝ) (e : L → ℕ) (v : ℝ) : ℝ :=
    shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g e v
  obtain ⟨⟨B, hB, hW, hWd, hQb⟩, ⟨hOrth, hScaled, hXm, hXb⟩, hsplit⟩ :=
    exists_shcherbinaTirozziAuxCavity_split_path n D (M := M) (h := h) hκ r hrr ht₀ ht₁ hu₀
      hud huD hq hδ hA hA₁
  let C' {L : Type u} [DecidableEq L] (a b : L) (σ : L → ℝ^(N + 1)) :=
    X' (σ a) ⬝ᵥ X' (σ b) - (Y' ⬝ᵥ Y' + if a = b then Real.sqrt (A * (ρ - q)) ^ 2 else 0)
  let D' (v : ℝ) := (1 / 2) * ∑ a : T, ∑ b : T, replicaPairCoeff R a b *
    J (fun σ => f (σ ∘ some ∘ some) * C' a b σ) (δ a b) v
  have hEndpoint :=
    hasDerivWithinAt_zero_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div
      (volume : Measure (ℝ^(N + 1))) P hκ (fun _ => by positivity)
      (integrable_cavity_confinement_pow κ h r hrr (fun _ => u) hD₀)
      (measurable_cavity_exponent (fun _ => huM) t)
      (fun d σ => neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr ht₀ ht₁ (fun _ => hu₀) d.2.1
        d.2.2 σ)
      (fun d _ hσ => le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one κ h d.1 hrr ht₀ ht₁
        (fun _ => hu) (fun _ => hDu) d.2.1 d.2.2 hσ)
      X' Y' hXm hXb hOrth (Real.sqrt (A * (ρ - q)))
      (W := W) (fun x => (hW x).1) (fun x => (hW x).2) (fun j hj => hWd j (by omega)) hB
      (fun j hj => hQb j (by omega)) d hd hf hfb ((hWd (n + 2) (by omega)).continuous)
  change HasDerivWithinAt (J f d) (D' 0) (Ici 0) 0 ∧
    Tendsto (deriv (J f d)) (𝓝[>] 0) (𝓝 (D' 0)) at hEndpoint
  have hterm (a b : T) :
      J (fun σ => f (σ ∘ some ∘ some) * C' a b σ) (δ a b) 0 =
        A * J₀ (fun σ => f (σ ∘ some ∘ some) * C a b σ) (δ a b) 0 := by
    have he : Function.Injective (fun i : R => (some (some i) : T)) :=
      (Option.some_injective (Option R)).comp (Option.some_injective R)
    have hFm : Measurable fun σ : T → ℝ^(N + 1) => f (σ ∘ some ∘ some) * C' a b σ :=
      measurable_comp_mul_dotProduct_sub hXm hf (fun i => some (some i)) a b _
    have hFb (σ : T → ℝ^(N + 1)) :=
      abs_comp_mul_dotProduct_sub_le (Y := Y') hXb hfb he
        (s := if a = b then Real.sqrt (A * (ρ - q)) ^ 2 else 0)
        (B := Real.sqrt (A * (ρ - q)) ^ 2) (by split <;> simp) a b σ
    have htransport := hsplit hFm hFb (δ a b)
      (fun i => elim'_add_ite_add_ite_le hd a b i) 0 ⟨le_rfl, hA.le⟩
    rw [mul_zero] at htransport
    change J (fun σ => f (σ ∘ some ∘ some) * C' a b σ) (δ a b) 0 = _
    refine htransport.symm.trans ?_
    have hF : (fun σ : T → ℝ^(N + 1) => f (σ ∘ some ∘ some) * C' a b σ) =
        fun σ => A * (f (σ ∘ some ∘ some) * C a b σ) := by
      funext σ
      have hscale : C' a b σ = A * C a b σ := hScaled (σ a) (σ b) (a = b)
      rw [hscale]
      ring
    rw [hF]
    exact shcherbinaTirozziAuxCavityMarked_const_mul N M κ h r rBar t q ρ u _ (δ a b) 0 A
  have hValue : D' 0 = A * D₀ 0 := by
    have hComm (a b : T) (x : ℝ) :
        replicaPairCoeff R a b * (A * x) = A * (replicaPairCoeff R a b * x) := mul_left_comm _ _ _
    dsimp only [D', D₀]
    simp_rw [hterm, J₀, hComm, ← Finset.mul_sum]
    exact mul_left_comm _ _ _
  have hL (v : ℝ) : HasDerivAt (fun v => A⁻¹ * v) A⁻¹ v := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id v).const_mul A⁻¹
  have hEq (v : ℝ) (hv : v ∈ Icc (0 : ℝ) A) : J₀ f d v = J f d (A⁻¹ * v) :=
    hsplit hf hfb d (fun i => (hd i).trans (by omega)) v hv
  have hEqNear : J₀ f d =ᶠ[𝓝[Ici (0 : ℝ)] 0] J f d ∘ fun v => A⁻¹ * v := by
    filter_upwards [Ico_mem_nhdsGE hA] with v hv using hEq v ⟨hv.1, hv.2.le⟩
  have hCancel : D' 0 * A⁻¹ = D₀ 0 := by
    rw [hValue, mul_comm A, mul_inv_cancel_right₀ hA.ne']
  have hLmap : MapsTo (fun v => A⁻¹ * v) (Ici (0 : ℝ)) (Ici 0) :=
    fun v hv => mul_nonneg (inv_nonneg.2 hA.le) hv
  have hRight := hEndpoint.1.comp_of_eq 0 ((hL 0).hasDerivWithinAt) hLmap (mul_zero _).symm
  change HasDerivWithinAt (J₀ f d) (D₀ 0) (Ici 0) 0 ∧
    Tendsto (deriv (J₀ f d)) (𝓝[>] 0) (𝓝 (D₀ 0))
  refine ⟨hCancel ▸ hRight.congr_of_eventuallyEq_of_mem hEqNear self_mem_Ici, ?_⟩
  have hLlim : Tendsto (fun v => A⁻¹ * v) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    simpa only [mul_zero] using (continuous_const_mul A⁻¹).continuousWithinAt.tendsto_nhdsWithin
      (s := Ioi (0 : ℝ)) (t := Ioi 0) (x := 0) fun v hv => mul_pos (inv_pos.2 hA) hv
  have hDerivEq : deriv (J₀ f d) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun v => deriv (J f d) (A⁻¹ * v) * A⁻¹) := by
    filter_upwards [Ioo_mem_nhdsGT hA] with v hv
    have he : J₀ f d =ᶠ[𝓝 v] fun x => J f d (A⁻¹ * x) := by
      filter_upwards [Ioo_mem_nhds hv.1 hv.2] with x hx using hEq x ⟨hx.1.le, hx.2.le⟩
    rw [he.deriv_eq]
    simpa only [smul_eq_mul, mul_comm] using deriv_comp_mul_left A⁻¹ (J f d) v
  rw [← hCancel]
  exact ((hEndpoint.2.comp hLlim).mul_const A⁻¹).congr' hDerivEq.symm

/-- At an interior auxiliary time with positive thermal variance, both derivatives
of the marked average exist. The smoothed path supplies the two derivatives even
when the original potential has derivatives only through order `n+2`. -/
theorem hasDerivAt_deriv_shcherbinaTirozziAuxCavityMarked
    {R : Type u} [Fintype R] {n : ℕ} {D : ℝ}
    {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {u : ℝ → ℝ} (hu₀ : ∀ x, u x ≤ 0)
    (hud : ∀ j < n + 2, Differentiable ℝ (iteratedDeriv j u))
    (huD : ∀ j, 1 ≤ j → j ≤ n + 2 → ∀ x, |iteratedDeriv j u x| ≤ D)
    {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f)
    {C_f : ℝ} {m : ℕ} (hfb : ∀ σ, |f σ| ≤ C_f * ∏ i, (1 + ‖σ i‖) ^ m)
    (d : R → ℕ) (hd : ∀ i, d i ≤ n) {q ρ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < ρ - q) {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u f d) v₀ ∧
      DifferentiableAt ℝ
        (deriv (shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u f d)) v₀ := by
  classical
  have hu : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hDu (x : ℝ) : |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huD 1 le_rfl (by omega) x
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hDu 0)
  let A := (1 + v₀) / 2
  have hA : 0 < A := by dsimp only [A]; linarith [hv₀.1]
  have hAv : v₀ < A := by dsimp only [A]; linarith [hv₀.2]
  have hA₁ : A < 1 := by dsimp only [A]; linarith [hv₀.2]
  have hw₀ : A⁻¹ * v₀ ∈ Ioo (0 : ℝ) 1 := by
    rw [← div_eq_inv_mul]
    exact ⟨div_pos hv₀.1 hA, (div_lt_one hA).2 hAv⟩
  obtain ⟨⟨B, hB, hW, hWd, hQb⟩, ⟨hOrth, -, hXm, hXb⟩, hsplit⟩ :=
    exists_shcherbinaTirozziAuxCavity_split_path n D (M := M) (h := h) hκ r hrr ht₀ ht₁ hu₀
      hud huD hq hδ hA hA₁
  have hlocal := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hv₀.1 hAv) fun v hv =>
    hsplit hf hfb d (fun i => (hd i).trans (by omega)) v (Ioo_subset_Icc_self hv)
  have hFirst :=
    hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div_sum
      (volume : Measure (ℝ^(N + 1)))
      ((gaussianReal 0 r).prod
        ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)))
      hκ (fun _ => by positivity)
      (integrable_cavity_confinement_pow κ h r hrr (fun _ => u) hD₀)
      (measurable_cavity_exponent (fun _ => hu.continuous.measurable) t)
      (fun d σ => neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr ht₀ ht₁ (fun _ => hu₀) d.2.1
        d.2.2 σ)
      (fun d _ hσ => le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one κ h d.1 hrr ht₀ ht₁
        (fun _ => hu) (fun _ => hDu) d.2.1 d.2.2 hσ)
      _ _ hXm hXb hOrth (Real.sqrt (A * (ρ - q))) (fun x => (hW x).1) (fun x => (hW x).2)
      (fun j hj => hWd j (by omega)) hB (fun j hj => hQb j (by omega)) d hd hf hfb hw₀
  have hSecond :=
    hasDerivAt_deriv_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div
      (volume : Measure (ℝ^(N + 1)))
      ((gaussianReal 0 r).prod
        ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)))
      hκ (fun _ => by positivity)
      (integrable_cavity_confinement_pow κ h r hrr (fun _ => u) hD₀)
      (measurable_cavity_exponent (fun _ => hu.continuous.measurable) t)
      (fun d σ => neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr ht₀ ht₁ (fun _ => hu₀) d.2.1
        d.2.2 σ)
      (fun d _ hσ => le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one κ h d.1 hrr ht₀ ht₁
        (fun _ => hu) (fun _ => hDu) d.2.1 d.2.2 hσ)
      _ _ hXm hXb hOrth (Real.sqrt (A * (ρ - q))) (fun x => (hW x).1) (fun x => (hW x).2)
      hWd hB hQb d hd hf hfb hw₀
  exact differentiableAt_and_differentiableAt_deriv_of_eventuallyEq_comp_mul_left hlocal
    hFirst.differentiableAt hSecond.differentiableAt

/-- At zero, a marked auxiliary cavity average separates into an old-system spin average
and a Gaussian coefficient. Polynomial bounds on the spin observable are unnecessary. -/
theorem abs_integral_shcherbinaTirozziAuxCavity_zero_mul_prod_le
    {N M : ℕ} {R : Type*} [Fintype R]
    (κ h : ℝ) (r : ℝ≥0) (rBar t q ρ : ℝ) {u : ℝ → ℝ}
    (hu : Measurable u) (hu₀ : ∀ x, u x ≤ 0)
    (ψ : R → ℝ → ℝ) (hψm : ∀ j, Measurable (ψ j)) {B : R → ℝ}
    (hψb : ∀ j x, |ψ j x| ≤ B j) (f : (R → ℝ^(N + 1)) → ℝ) :
    let P := (gaussianReal 0 r).prod
      ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
    let γ := gaussianReal 0 1
    let ν := (volume : Measure (ℝ^(N + 1))).prod γ
    let E₀ (ω₀ : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) (x : ℝ^(N + 1)) :=
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t ω₀.1 (fun _ => u) ω₀.2.1 ω₀.2.2 x
    let S (v : ℝ) (ω : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :=
      Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ *
        ((∑ i : Fin N, ω (Sum.inl i.castSucc) * p.1 i.castSucc) +
          Real.sqrt t * (ω (Sum.inl (Fin.last N)) * p.1 (Fin.last N)))) +
        Real.sqrt (1 - v) * (Real.sqrt q * ω (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
    |∫ ω₀, ∫ w, ∫ σ : R → ℝ^(N + 1) × ℝ, f (fun i => (σ i).1) *
          ∏ i, ψ i (S 0 w (σ i))
        ∂(Measure.pi fun _ : R => ν.tilted fun p => E₀ ω₀ p.1 + u (S 0 w p))
        ∂(Measure.pi fun _ : Fin (N + 1) ⊕ Unit => γ) ∂P| ≤
      (∏ j, B j) * |∫ ω₀, ∫ σ, f σ ∂(Measure.pi fun _ : R =>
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
  have hbound (z : ℝ) : |Z z| ≤ ∏ j, B j := by
    have h : IsProbabilityMeasure (γ.tilted (V z)) :=
      isProbabilityMeasure_tilted (integrable_exp_comp_add_gaussianReal hu hu₀ (Real.sqrt q * z) c)
    have hG (ξ : R → ℝ) : ‖G z ξ‖ ≤ ∏ j, B j := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hψb i _
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (ae_of_all (Measure.pi fun _ : R => γ.tilted (V z)) hG)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const
      (ae_of_all γ (fun z => (Real.norm_eq_abs _).trans_le (hbound z)))

end SpinGlasses
