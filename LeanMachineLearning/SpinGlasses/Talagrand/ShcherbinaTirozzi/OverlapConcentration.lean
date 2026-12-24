/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Measurable
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.Concentration
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Moments

/-!
# The Shcherbina--Tirozzi model: concentration of the overlaps under the Gibbs measure

For every realization of the disorder the Gibbs measure is uniformly log-concave, so Maurey's
inequality controls Lipschitz functions of the configuration. Since the measure essentially lives
on a ball of radius `√(B^*)`, the overlaps `R_{1,2} = σ¹ · σ² / N` and `R_{1,1} = ‖σ‖² / N`
concentrate around their Gibbs averages (Talagrand, Theorem 3.1.11), and, after averaging over
the disorder, at rate `(K k / N)^k` (Proposition 3.1.12). The constants depend only on
`κ₀, h₀, D`.

## Main declarations

* `SpinGlasses.integral_sub_integral_pow_shcherbinaTirozziGibbs_le`: Maurey's inequality for the
  Gibbs measure.
* `SpinGlasses.exists_integral_shcherbinaTirozzi_overlap_sub_mean_pow_le`: Eq. (3.34).
* `SpinGlasses.exists_integral_shcherbinaTirozzi_selfOverlap_sub_mean_pow_le`: Eq. (3.35).
* `SpinGlasses.exists_integral_integral_shcherbinaTirozzi_overlap_sub_mean_pow_le`: Eq. (3.42).
* `SpinGlasses.exists_integral_integral_shcherbinaTirozzi_selfOverlap_sub_mean_pow_le`:
  Eq. (3.43).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace Real ENNReal

namespace SpinGlasses

local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

variable {N M : ℕ}

/-- **Maurey's inequality for the Gibbs measure** (Talagrand, Theorem 3.1.4 applied to (3.5)):
for concave `u ≤ 0` and an `A`-Lipschitz function `f` of the configuration,
`⟨(f - ⟨f⟩) ^ (2 k)⟩ ≤ 4 (8 k A² / κ) ^ k`. -/
theorem integral_sub_integral_pow_shcherbinaTirozziGibbs_le {κ h : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, ConcaveOn ℝ Set.univ (u k)) (hu0 : ∀ k x, u k x ≤ 0) (g : Fin M → Fin N → ℝ)
    (g₀ : Fin N → ℝ) {f : ℝ^N → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hlip : ∀ x y, |f x - f y| ≤ A * ‖x - y‖) (k : ℕ) :
    Integrable (fun σ => (f σ - ∫ τ, f τ
          ∂(volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ)) ^ (2 * k))
        (volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ) ∧
      ∫ σ, (f σ - ∫ τ, f τ
          ∂(volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ)) ^ (2 * k)
          ∂(volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ) ≤
        4 * (8 * k * A ^ 2 / κ) ^ k := by
  have key := integral_sub_integral_pow_le_of_lipschitz (μ₀ := volume) (C := Set.univ)
    (H := shcherbinaTirozziHamiltonian κ h u g g₀) convex_univ (NeZero.ne _)
    (integrableOn_univ.2 (integrable_exp_neg_shcherbinaTirozziHamiltonian hκ
      (fun k => (hu k).measurable_of_univ) hu0 g g₀))
    (fun x _ y _ => shcherbinaTirozziHamiltonian_midpoint_gap κ h hu g g₀ x y) hκ hA
    (fun x _ y _ => hlip x y) k
  simpa only [Measure.restrict_univ] using key

/-- The hypotheses of the general concentration theorems for the Gibbs measure. -/
private theorem concentration_shcherbinaTirozziGibbs {κ₀ κ h K₁ : ℝ} (hκ₀ : 0 < κ₀)
    (hκ : κ₀ ≤ κ) {u : Fin M → ℝ → ℝ} (hu : ∀ k, ConcaveOn ℝ Set.univ (u k))
    (hu0 : ∀ k x, u k x ≤ 0) (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) {G : Measure (ℝ^N)}
    (hG : G = volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ) {k : ℕ}
    (hk : k ≤ N) (hle : ∫ σ, Real.exp (κ / 2 * ‖σ‖ ^ 2)
        ∂(volume.tilted fun σ : ℝ^N => -shcherbinaTirozziHamiltonian κ h u g g₀ σ) ≤
      Real.exp (K₁ * (N + √(∑ k, ∑ i, g k i ^ 2) + ∑ i, g₀ i ^ 2))) :
    IsProbabilityMeasure G ∧ (k : ℝ) ≤ N + √(∑ k, ∑ i, g k i ^ 2) + ∑ i, g₀ i ^ 2 ∧
      (Integrable (fun x : ℝ^N => Real.exp (κ₀ / 2 * ‖x‖ ^ 2)) G ∧
        ∫ x, Real.exp (κ₀ / 2 * ‖x‖ ^ 2) ∂G ≤
          Real.exp (K₁ * (N + √(∑ k, ∑ i, g k i ^ 2) + ∑ i, g₀ i ^ 2))) ∧
      ∀ {f : ℝ^N → ℝ} {A : ℝ}, 0 ≤ A → (∀ x y, |f x - f y| ≤ A * ‖x - y‖) →
        Integrable (fun x => (f x - ∫ y, f y ∂G) ^ (2 * k)) G ∧
          ∫ x, (f x - ∫ y, f y ∂G) ^ (2 * k) ∂G ≤ 4 * (8 * k * A ^ 2 / κ₀) ^ k := by
  have hκ0 := hκ₀.trans_le hκ
  have hum := fun k => (hu k).measurable_of_univ
  subst hG
  have hexp := integrable_and_integral_exp_mul_le_of_le (s := κ₀ / 2) (by fun_prop)
    (ae_of_all _ fun σ : ℝ^N => sq_nonneg ‖σ‖) (by linarith)
    (integral_exp_half_sq_norm_shcherbinaTirozziGibbs_le (h := h) hκ0 hum hu0 g g₀).1
  refine ⟨isProbabilityMeasure_shcherbinaTirozziGibbs hκ0 hum hu0 g g₀, ?_,
    ⟨hexp.1, hexp.2.trans hle⟩, fun {f A} hA hf => ?_⟩
  · have h1 : (k : ℝ) ≤ N := by exact_mod_cast hk
    have h2 : 0 ≤ ∑ i, g₀ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith [Real.sqrt_nonneg (∑ k, ∑ i, g k i ^ 2)]
  · obtain ⟨h1, h2⟩ :=
      integral_sub_integral_pow_shcherbinaTirozziGibbs_le (h := h) hκ0 hu hu0 g g₀ hA hf k
    exact ⟨h1, h2.trans (by gcongr)⟩

/-- **Theorem 3.1.11, Eq. (3.34):** for `k ≤ N`,
`⟨(R_{1,2} - ⟨R_{1,2}⟩) ^ (2 k)⟩ ≤ (K k B^* / N²) ^ k`. -/
theorem exists_integral_shcherbinaTirozzi_overlap_sub_mean_pow_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ) (g : Fin M → Fin N → ℝ)
      (g₀ : Fin N → ℝ), κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * N → k ≤ N →
      (∀ k, ConcaveOn ℝ Set.univ (u k)) → (∀ k x, u k x ≤ 0) → (∀ k x, -D * (1 + |x|) ≤ u k x) →
      ∀ G : Measure (ℝ^N),
        G = volume.tilted (fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ) →
        Integrable (fun p : ℝ^N × ℝ^N =>
            ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - ∫ q, (N : ℝ)⁻¹ * ⟪q.1, q.2⟫ ∂(G.prod G)) ^ (2 * k))
            (G.prod G) ∧
          ∫ p, ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - ∫ q, (N : ℝ)⁻¹ * ⟪q.1, q.2⟫ ∂(G.prod G)) ^ (2 * k)
              ∂(G.prod G) ≤
            (K * k * (N + Real.sqrt (∑ k, ∑ i, g k i ^ 2) + ∑ i, g₀ i ^ 2) /
              (N : ℝ) ^ 2) ^ k := by
  obtain ⟨K₁, hK₁, h317⟩ :=
    exists_integral_exp_half_sq_norm_shcherbinaTirozziGibbs_le_exp κ₀ h₀ D hκ₀
  refine ⟨128 * (4 / κ₀ * (4 + K₁)) / κ₀, by positivity,
    fun N M k κ h u g g₀ hκ hh hM hk hu hu0 hD G hG => ?_⟩
  obtain ⟨_, h1, ⟨h2, h3⟩, h4⟩ := concentration_shcherbinaTirozziGibbs hκ₀ hκ hu hu0 g g₀ hG hk
    (h317 N M κ h u g g₀ hκ hh hM (fun k => (hu k).measurable_of_univ) hu0 hD)
  have h := integral_inner_sub_integral_pow_le hκ₀ hK₁ h1 h2 h3 h4 (N : ℝ)⁻¹
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [inv_pow, ← div_eq_mul_inv]

/-- **Theorem 3.1.11, Eq. (3.35):** for `k ≤ N`,
`⟨(R_{1,1} - ⟨R_{1,1}⟩) ^ (2 k)⟩ ≤ (K k B^* / N²) ^ k`. -/
theorem exists_integral_shcherbinaTirozzi_selfOverlap_sub_mean_pow_le (κ₀ h₀ D : ℝ)
    (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ) (g : Fin M → Fin N → ℝ)
      (g₀ : Fin N → ℝ), κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * N → k ≤ N →
      (∀ k, ConcaveOn ℝ Set.univ (u k)) → (∀ k x, u k x ≤ 0) → (∀ k x, -D * (1 + |x|) ≤ u k x) →
      ∀ G : Measure (ℝ^N),
        G = volume.tilted (fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ) →
        Integrable (fun σ : ℝ^N =>
            ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ∫ τ, (N : ℝ)⁻¹ * ‖τ‖ ^ 2 ∂G) ^ (2 * k)) G ∧
          ∫ σ, ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ∫ τ, (N : ℝ)⁻¹ * ‖τ‖ ^ 2 ∂G) ^ (2 * k) ∂G ≤
            (K * k * (N + Real.sqrt (∑ k, ∑ i, g k i ^ 2) + ∑ i, g₀ i ^ 2) /
              (N : ℝ) ^ 2) ^ k := by
  obtain ⟨K₁, hK₁, h317⟩ :=
    exists_integral_exp_half_sq_norm_shcherbinaTirozziGibbs_le_exp κ₀ h₀ D hκ₀
  refine ⟨512 * (K₁ + 2) / κ₀ ^ 2 + 16 * (4 / κ₀ * (4 + K₁)) ^ 2, by positivity,
    fun N M k κ h u g g₀ hκ hh hM hk hu hu0 hD G hG => ?_⟩
  obtain ⟨_, h1, ⟨h2, h3⟩, h4⟩ := concentration_shcherbinaTirozziGibbs hκ₀ hκ hu hu0 g g₀ hG hk
    (h317 N M κ h u g g₀ hκ hh hM (fun k => (hu k).measurable_of_univ) hu0 hD)
  have h := integral_norm_sq_sub_integral_pow_le hκ₀ hK₁ h1 h2 h3 h4 (N : ℝ)⁻¹
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [inv_pow, ← div_eq_mul_inv]

/-- **Proposition 3.1.12, Eq. (3.42):** for `k ≤ N`,
`𝔼⟨(R_{1,2} - ⟨R_{1,2}⟩) ^ (2 k)⟩ ≤ (K k / N) ^ k` over the standard Gaussian disorder. -/
theorem exists_integral_integral_shcherbinaTirozzi_overlap_sub_mean_pow_le (κ₀ h₀ D : ℝ)
    (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ), κ₀ ≤ κ → |h| ≤ h₀ →
      M ≤ 10 * N → k ≤ N → (∀ k, ConcaveOn ℝ Set.univ (u k)) → (∀ k x, u k x ≤ 0) →
      (∀ k x, -D * (1 + |x|) ≤ u k x) →
      ∀ G : (Fin M → Fin N → ℝ) × (Fin N → ℝ) → Measure (ℝ^N),
        (∀ d, G d = volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ) →
        ∀ P : Measure ((Fin M → Fin N → ℝ) × (Fin N → ℝ)),
        P = (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1) →
        Integrable (fun d => ∫ p, ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ -
              ∫ q, (N : ℝ)⁻¹ * ⟪q.1, q.2⟫ ∂((G d).prod (G d))) ^ (2 * k)
              ∂((G d).prod (G d))) P ∧
          ∫ d, ∫ p, ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ -
              ∫ q, (N : ℝ)⁻¹ * ⟪q.1, q.2⟫ ∂((G d).prod (G d))) ^ (2 * k)
              ∂((G d).prod (G d)) ∂P ≤ (K * k / N) ^ k := by
  obtain ⟨K, hK, h334⟩ := exists_integral_shcherbinaTirozzi_overlap_sub_mean_pow_le κ₀ h₀ D hκ₀
  refine ⟨40 * K, by positivity,
    fun N M k κ h u hκ hh hM hk hu hu0 hD G hG P hP => ?_⟩
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hum := fun k => (hu k).measurable_of_univ
  have : IsProbabilityMeasure P := by rw [hP]; infer_instance
  have : ∀ d, IsProbabilityMeasure (G d) := fun d => by
    rw [hG d]
    exact isProbabilityMeasure_shcherbinaTirozziGibbs (hκ₀.trans_le hκ) hum hu0 d.1 d.2
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hN : 1 ≤ N := by omega
  -- measurability in the disorder
  have hE : Measurable fun p : ((Fin M → Fin N → ℝ) × (Fin N → ℝ)) ×
      ℝ^N => -shcherbinaTirozziHamiltonian κ h u p.1.1 p.1.2 p.2 :=
    (measurable_shcherbinaTirozziHamiltonian κ h hum).neg
  have h12m : Measurable fun p : ((Fin M → Fin N → ℝ) × (Fin N → ℝ)) ×
      (ℝ^N × ℝ^N) => (N : ℝ)⁻¹ * ⟪p.2.1, p.2.2⟫ := by
    fun_prop
  have h12i : ∀ d, Integrable (fun q : ℝ^N × ℝ^N =>
      (N : ℝ)⁻¹ * ⟪q.1, q.2⟫) ((G d).prod (G d)) := fun d => by
    have h1 : Integrable (fun σ : ℝ^N => σ) (G d) := by
      rw [hG d]
      exact (memLp_id_shcherbinaTirozziGibbs hκ0 hum hu0 d.1 d.2).integrable one_le_two
    exact (h1.inner_fst_snd h1).const_mul _
  have hmeas2 : ∀ F : (Fin M → Fin N → ℝ) × (Fin N → ℝ) →
      ℝ^N × ℝ^N → ℝ,
      (Measurable fun p : ((Fin M → Fin N → ℝ) × (Fin N → ℝ)) ×
        (ℝ^N × ℝ^N) => F p.1 p.2) →
      (∀ d, Integrable (F d) ((G d).prod (G d))) →
      Measurable fun d => ∫ p, F d p ∂((G d).prod (G d)) := fun F hF hFi => by
    simp only [hG] at hFi ⊢
    exact measurable_integral_prod_tilted_dep hE hF hFi
  -- name the Gibbs average of the overlap so that it is not unfolded during unification
  obtain ⟨m, hm⟩ : ∃ m : (Fin M → Fin N → ℝ) × (Fin N → ℝ) → ℝ, ∀ d,
      ∫ q, (N : ℝ)⁻¹ * ⟪q.1, q.2⟫ ∂((G d).prod (G d)) = m d := ⟨_, fun _ => rfl⟩
  have hmm : Measurable m := by
    have h := hmeas2 (fun _ q => (N : ℝ)⁻¹ * ⟪q.1, q.2⟫) h12m h12i
    exact (funext hm) ▸ h
  have hfix := fun d : (Fin M → Fin N → ℝ) × (Fin N → ℝ) =>
    h334 N M k κ h u d.1 d.2 hκ hh hM hk hu hu0 hD (G d) (hG d)
  simp only [hm] at hfix ⊢
  have hFj : Measurable fun p : ((Fin M → Fin N → ℝ) × (Fin N → ℝ)) ×
      (ℝ^N × ℝ^N) =>
      ((N : ℝ)⁻¹ * ⟪p.2.1, p.2.2⟫ - m p.1) ^ (2 * k) :=
    (h12m.sub (hmm.comp measurable_fst)).pow_const _
  have hFm := hmeas2 (fun d p => ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - m d) ^ (2 * k)) hFj
    fun d => (hfix d).1
  have hB := integral_shcherbinaTirozzi_radius_pow_le (N := N) (M := M) hM hk
  rw [← hP] at hB
  set c : ℝ := (K * k / (N : ℝ) ^ 2) ^ k with hc
  have hc0 : 0 ≤ c := by positivity
  have hbound : ∀ d : (Fin M → Fin N → ℝ) × (Fin N → ℝ),
      (K * k * (N + Real.sqrt (∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) / (N : ℝ) ^ 2) ^ k =
        c * (N + Real.sqrt (∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) ^ k := fun d => by
    rw [hc, ← mul_pow]
    congr 1
    ring
  have hdom := hB.1.const_mul c
  have hFnn : ∀ d, 0 ≤ ∫ p, ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - m d) ^ (2 * k) ∂((G d).prod (G d)) :=
    fun d => integral_nonneg fun p => (even_two_mul k).pow_nonneg _
  have hi : Integrable (fun d => ∫ p, ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - m d) ^ (2 * k)
      ∂((G d).prod (G d))) P :=
    Integrable.mono' hdom hFm.aestronglyMeasurable (ae_of_all _ fun d => by
      rw [Real.norm_of_nonneg (hFnn d), ← hbound]
      exact (hfix d).2)
  refine ⟨hi, (integral_mono hi hdom fun d => (hfix d).2.trans_eq (hbound d)).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hB.2 hc0).trans_eq ?_
  rw [hc, ← mul_pow]
  congr 1
  field_simp

/-- **Proposition 3.1.12, Eq. (3.43):** for `k ≤ N`,
`𝔼⟨(R_{1,1} - ⟨R_{1,1}⟩) ^ (2 k)⟩ ≤ (K k / N) ^ k` over the standard Gaussian disorder. -/
theorem exists_integral_integral_shcherbinaTirozzi_selfOverlap_sub_mean_pow_le (κ₀ h₀ D : ℝ)
    (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ), κ₀ ≤ κ → |h| ≤ h₀ →
      M ≤ 10 * N → k ≤ N → (∀ k, ConcaveOn ℝ Set.univ (u k)) → (∀ k x, u k x ≤ 0) →
      (∀ k x, -D * (1 + |x|) ≤ u k x) →
      ∀ G : (Fin M → Fin N → ℝ) × (Fin N → ℝ) → Measure (ℝ^N),
        (∀ d, G d = volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ) →
        ∀ P : Measure ((Fin M → Fin N → ℝ) × (Fin N → ℝ)),
        P = (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1) →
        Integrable (fun d => ∫ σ, ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 -
              ∫ τ, (N : ℝ)⁻¹ * ‖τ‖ ^ 2 ∂(G d)) ^ (2 * k) ∂(G d)) P ∧
          ∫ d, ∫ σ, ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 -
              ∫ τ, (N : ℝ)⁻¹ * ‖τ‖ ^ 2 ∂(G d)) ^ (2 * k) ∂(G d) ∂P ≤ (K * k / N) ^ k := by
  obtain ⟨K, hK, h335⟩ :=
    exists_integral_shcherbinaTirozzi_selfOverlap_sub_mean_pow_le κ₀ h₀ D hκ₀
  refine ⟨40 * K, by positivity,
    fun N M k κ h u hκ hh hM hk hu hu0 hD G hG P hP => ?_⟩
  have hum := fun k => (hu k).measurable_of_univ
  have : IsProbabilityMeasure P := by rw [hP]; infer_instance
  have : ∀ d, IsProbabilityMeasure (G d) := fun d => by
    rw [hG d]
    exact isProbabilityMeasure_shcherbinaTirozziGibbs (hκ₀.trans_le hκ) hum hu0 d.1 d.2
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hN : 1 ≤ N := by omega
  have hE : Measurable fun p : ((Fin M → Fin N → ℝ) × (Fin N → ℝ)) ×
      ℝ^N => -shcherbinaTirozziHamiltonian κ h u p.1.1 p.1.2 p.2 :=
    (measurable_shcherbinaTirozziHamiltonian κ h hum).neg
  have hmean : Measurable fun d => ∫ τ, (N : ℝ)⁻¹ * ‖τ‖ ^ 2 ∂(G d) := by
    simp_rw [hG]
    exact measurable_integral_tilted hE (by fun_prop)
  have hsq : Measurable fun p : ((Fin M → Fin N → ℝ) × (Fin N → ℝ)) ×
      ℝ^N => (N : ℝ)⁻¹ * ‖p.2‖ ^ 2 := by fun_prop
  have hFm : Measurable fun d => ∫ σ, ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 -
      ∫ τ, (N : ℝ)⁻¹ * ‖τ‖ ^ 2 ∂(G d)) ^ (2 * k) ∂(G d) := by
    have h1 := measurable_integral_tilted_dep (μ := volume)
      (e := fun d σ => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)
      (Y := fun d σ => ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ∫ τ, (N : ℝ)⁻¹ * ‖τ‖ ^ 2 ∂(G d)) ^ (2 * k)) hE
      ((hsq.sub (hmean.comp measurable_fst)).pow_const _)
    simpa only [← hG] using h1
  have hfix := fun d : (Fin M → Fin N → ℝ) × (Fin N → ℝ) =>
    h335 N M k κ h u d.1 d.2 hκ hh hM hk hu hu0 hD (G d) (hG d)
  have hB := integral_shcherbinaTirozzi_radius_pow_le (N := N) (M := M) hM hk
  rw [← hP] at hB
  set c : ℝ := (K * k / (N : ℝ) ^ 2) ^ k with hc
  have hc0 : 0 ≤ c := by positivity
  have hbound : ∀ d : (Fin M → Fin N → ℝ) × (Fin N → ℝ),
      (K * k * (N + Real.sqrt (∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) / (N : ℝ) ^ 2) ^ k =
        c * (N + Real.sqrt (∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) ^ k := fun d => by
    rw [hc, ← mul_pow]
    congr 1
    ring
  have hdom := hB.1.const_mul c
  have hi : Integrable (fun d => ∫ σ, ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 -
      ∫ τ, (N : ℝ)⁻¹ * ‖τ‖ ^ 2 ∂(G d)) ^ (2 * k) ∂(G d)) P :=
    Integrable.mono' hdom hFm.aestronglyMeasurable (ae_of_all _ fun d => by
      rw [Real.norm_of_nonneg (integral_nonneg fun σ => (even_two_mul k).pow_nonneg _),
        ← hbound]
      exact (hfix d).2)
  refine ⟨hi, (integral_mono hi hdom fun d => (hfix d).2.trans_eq (hbound d)).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hB.2 hc0).trans_eq ?_
  rw [hc, ← mul_pow]
  congr 1
  field_simp

end SpinGlasses
