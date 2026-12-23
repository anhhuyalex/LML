/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingOverlapStep

/-!
# Higher moments and exponential concentration of the overlap (Talagrand Section 2.5, Theorem 2.5.1)

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.5, Theorem 2.5.1,
Eqs. (2.94)--(2.98).

For the `s`-interpolating Hamiltonian (2.76) on `N + 1` spins and `M` constraints at any
`s ∈ [0, 1]`, under assumption (2.7) and small load `α K(D) ≤ 1`, any solution `(q, r)` of (2.68)
satisfies
$$\forall k \ge 0, \quad
  \nu_s\!\left((R_{1,2} - q)^{2k}\right) \le \left(\frac{64 k}{N + 1}\right)^k.$$
Proving the bound uniformly over `s ∈ [0, 1]` establishes both Theorem 2.5.1 (`s = 1`) and the
uniformity exercise required in the proof of Theorem 2.5.3.

We also deduce an exponential square-moment corollary (an addition beyond the printed text):
for `0 ≤ c ≤ 1 / 200` (inside `c < 1 / (64 e)`),
$$\nu_s\!\left(\exp\!\left(c (N + 1) (R_{1,2} - q)^2\right)\right) \le 8.$$
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

/-- **Induction over `k` for all partial sums `A_n` (`n : Fin (N + 1)`) at `M + 1` constraints
(Eq. (2.95)).** -/
private lemma integral_interpolating_partial_overlap_pow_le_succ_constraints
    {D K_der K_dom : ℝ}
    (h_der : ∀ (N M : ℕ) {s t q : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 →
      q ∈ Icc (0 : ℝ) 1 → ∀ (r : ℝ) {u : ℝ → ℝ},
      (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
      ∀ (f : (Fin 2 → PerceptronSpin N) → ℝ) {p₁ p₂ : ℝ}, p₁.HolderConjugate p₂ →
      let α : ℝ := ((M : ℝ) + 1) / ((N : ℝ) + 1)
      let d_spin (σ τ : PerceptronSpin N) : ℝ :=
        |((∑ i, ((σ.1 i : ℤ) : ℝ) * ((τ.1 i : ℤ) : ℝ)) +
          ((σ.2 : ℤ) : ℝ) * ((τ.2 : ℤ) : ℝ)) / (N + 1) - q|
      let rhat := perceptronRhat u q
      let v : ℝ≥0 := (s * (α * rhat)).toNNReal
      let P := interpSPDisorder N (M + 1) v
      let μ (ω : InterpSPDisorder N (M + 1)) :=
        (interpSPBase N (M + 1)).tilted (interpSPEnergy u s t q r ω)
      ∃ d',
        HasDerivAt
          (fun t' => ∫ ω, ∫ x : Fin 2 → InterpSPState N (M + 1), f (fun l => (x l).1)
            ∂(Measure.pi fun _ : Fin 2 =>
              (interpSPBase N (M + 1)).tilted (interpSPEnergy u s t' q r ω)) ∂P)
          d' t ∧
        |d'| ≤ α * K_der *
          ((∫ ω, ∫ x : Fin 2 → InterpSPState N (M + 1),
              |f (fun l => (x l).1)| ^ p₁ ∂(Measure.pi fun _ : Fin 2 => μ ω) ∂P) ^ (1 / p₁) *
            (∫ ω, ∫ a : Fin 2 → InterpSPState N (M + 1),
              d_spin (a 0).1 (a 1).1 ^ p₂ ∂(Measure.pi fun _ : Fin 2 => μ ω) ∂P) ^ (1 / p₂) +
            1 / (N + 1) *
              ∫ ω, ∫ x : Fin 2 → InterpSPState N (M + 1),
                |f (fun l => (x l).1)| ∂(Measure.pi fun _ : Fin 2 => μ ω) ∂P))
    (h_dom : ∀ (N M : ℕ) {s t q : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      q ∈ Icc (0 : ℝ) 1 → ∀ (r : ℝ) {u : ℝ → ℝ},
      (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
      ((M : ℝ) + 1) / ((N : ℝ) + 1) * K_dom ≤ 1 →
      ∀ (F : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ), (∀ σ, 0 ≤ F σ) →
      let α : ℝ := ((M : ℝ) + 1) / ((N : ℝ) + 1)
      let rhat := perceptronRhat u q
      let v : ℝ≥0 := (s * (α * rhat)).toNNReal
      let P_g := Measure.pi fun _ : Fin (M + 1) =>
        Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
      let P_z := Measure.pi fun _ : Fin (M + 1) => gaussianReal 0 1
      let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
      let P_s := (P_g.prod P_z).prod P_z'
      let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
        (Measure.pi fun _ : Fin (M + 1) => gaussianReal 0 1)
      let E_s (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ))
          (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) : ℝ :=
        (∑ j : Fin (M + 1), u (Real.sqrt s *
            ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
          Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j))) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
      (∫ ω, ∫ x : Fin 2 → InterpSPState N (M + 1),
          F (fun l => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x l).1.1 (x l).1.2)
          ∂(Measure.pi fun _ : Fin 2 =>
            (interpSPBase N (M + 1)).tilted (interpSPEnergy u s t q r ω))
          ∂(interpSPDisorder N (M + 1) v)) ≤
        2 * ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ), F (fun l => (σ l).1)
          ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) ∂P_s)
    {N M : ℕ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {u : ℝ → ℝ} (hd : ∀ j < 3, Differentiable ℝ (iteratedDeriv j u))
    (hb : ∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D)
    {q r : ℝ} (hq : q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1)
    (hr : r = (((M : ℝ) + 1) / ((N : ℝ) + 1)) * perceptronRhat u q)
    (hα_dom : ((M : ℝ) + 1) / ((N : ℝ) + 1) * K_dom ≤ 1)
    (hα_der : ((M : ℝ) + 1) / ((N : ℝ) + 1) * (32 * K_der) ≤ 1)
    (k : ℕ) (n : Fin (N + 1)) :
    let P_g := Measure.pi fun _ : Fin (M + 1) =>
      Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin (M + 1) => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_s := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin (M + 1) => gaussianReal 0 1)
    let E_s (ω : ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (M + 1) → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ)) : ℝ :=
      (∑ j : Fin (M + 1), u (Real.sqrt s *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j))) +
      ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin (M + 1) → ℝ),
        (((N : ℝ) + 1)⁻¹ *
          ∑ i ∈ Finset.Ici n, ((((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ) - q)) ^ (2 * k)
        ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) ∂P_s ≤
      (64 * (k : ℝ) / ((N : ℝ) + 1)) ^ k := by
  intro P_g P_z P_z' P_s μ_s E_s
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hv : (s * ((((M : ℝ) + 1) / ((N : ℝ) + 1)) * perceptronRhat u q)).toNNReal =
      (s * r).toNNReal := by rw [hr]
  have hqm : q ∈ Icc (0 : ℝ) 1 := by rw [hq]; exact integral_tanh_sq_sqrt_mem_Icc r
  have hr0 : 0 ≤ r := hr ▸ mul_nonneg (by positivity) (perceptronRhat_nonneg u q)
  refine interpFieldAvg_partialOverlap_pow_le (N := N) (M := M + 1) hu.continuous hu.abs_le
    hs hr0 hq (K := ((M : ℝ) + 1) / ((N : ℝ) + 1) * K_der) (by linarith)
    (fun t ht f p₁ p₂ hp => hv ▸ h_der N M hs ht hqm r hd hb f hp)
    (fun t ht F hF => hv ▸ h_dom N M hs ht hqm r hd hb hα_dom F hF) k n

/-! ### Zero-constraint (`M = 0`) case, Theorem 2.5.1, and exponential moment corollary -/

/-- **Higher overlap moments at `M = 0` constraints:** when `M = 0` (`q = 0, r = 0`), the
Hamiltonian `E_s` vanishes identically, so the spin marginal is the uniform hypercube law (`β = 0,
q = 0, h = 0` in `sk_overlap_moment_le`), giving `ν_s((R_{1,2} - 0)^{2k}) ≤ (64 k / (N + 1))^k`
for all `k : ℕ`. -/
private lemma integral_interpolating_overlap_pow_le_zero_constraints
    (N : ℕ) (u : ℝ → ℝ) (s : ℝ) (k : ℕ) :
    let P_g := Measure.pi fun _ : Fin 0 => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin 0 => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_s := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin 0 => gaussianReal 0 1)
    let E_s (ω : ((Fin 0 → Fin (N + 1) → ℝ) × (Fin 0 → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin 0 → ℝ)) : ℝ :=
      (∑ j : Fin 0, u (Real.sqrt s *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt 0 * ω.1.2 j + Real.sqrt (1 - 0) * x.2 j))) +
      ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt 0
    ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin 0 → ℝ),
        (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ) - 0) ^ (2 * k)
        ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) ∂P_s ≤
      (64 * (k : ℝ) / ((N : ℝ) + 1)) ^ k := by
  intro P_g P_z P_z' P_s μ_s E_s
  have hP0 : IsProbabilityMeasure P_s := by dsimp only [P_s, P_g, P_z, P_z']; infer_instance
  have hE0 (ω : ((Fin 0 → Fin (N + 1) → ℝ) × (Fin 0 → ℝ)) × (Fin (N + 1) → ℝ)) :
      E_s ω = 0 := by funext x; simp [E_s]
  have haux0 (ω : ((Fin 0 → Fin (N + 1) → ℝ) × (Fin 0 → ℝ)) × (Fin (N + 1) → ℝ))
      (Φ : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) :
      ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin 0 → ℝ), Φ (fun l => (σ l).1)
        ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) =
      ∫ τ : Fin 2 → Fin (N + 1) → ℤˣ, Φ τ
        ∂(Measure.pi fun _ : Fin 2 => (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted 0) := by
    rw [hE0 ω]
    have h0_split (x : (Fin (N + 1) → ℤˣ) × (Fin 0 → ℝ)) :
        (0 : (Fin (N + 1) → ℤˣ) × (Fin 0 → ℝ) → ℝ) x =
          (0 : (Fin (N + 1) → ℤˣ) → ℝ) x.1 + ∑ _j : Fin 0, (0 : ℝ) := by simp
    simp_rw [show (0 : (Fin (N + 1) → ℤˣ) × (Fin 0 → ℝ) → ℝ) = _ from funext h0_split]
    simpa using integral_pi_tilted_count_prod_sum (fun _ : Fin 0 => gaussianReal 0 1)
      (0 : (Fin (N + 1) → ℤˣ) → ℝ) (fun _ _ _ => (0 : ℝ))
      (fun _ _ => measurable_const) (fun _ => (0 : ℝ)) (fun _ _ _ => le_rfl) Φ
  let Φ_k (τ : Fin 2 → Fin (N + 1) → ℤˣ) : ℝ :=
    (((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ) - 0) ^ (2 * k)
  change (∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin 0 → ℝ), Φ_k (fun l => (σ l).1)
      ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) ∂P_s) ≤ _
  rw [integral_congr_ae (ae_of_all _ fun ω => haux0 ω Φ_k),
    integral_const, probReal_univ, one_smul]
  rcases k with _ | k
  · have : IsProbabilityMeasure ((Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted 0) :=
      isProbabilityMeasure_tilted Integrable.of_finite
    have h1 : Φ_k = fun _ => (1 : ℝ) := by funext _; simp [Φ_k]
    rw [h1, integral_const, probReal_univ, one_smul, pow_zero]
  · have hsk := sk_overlap_moment_le N 0 0 0 ⟨le_rfl, zero_le_one⟩ (by simp) (by norm_num)
      (k + 1) (Nat.succ_pos k)
    dsimp only at hsk
    have hsk_zero (g : FinPairs (N + 1) → ℝ) :
        (fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * (0 : ℝ) *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            (0 : ℝ) * ∑ i : Fin (N + 1), (a i : ℝ)) =
          (0 : (Fin (N + 1) → ℤˣ) → ℝ) := by
      funext a; simp
    simp_rw [hsk_zero, integral_const, probReal_univ, one_smul] at hsk
    simpa only [Φ_k, dotProduct] using hsk

/-- **Talagrand Theorem 2.5.1 (Eq. (2.94)), uniformly along the `s`-interpolating path:**
Given `D ∈ ℝ`, there exists `K ≥ 0` (chosen before `N, M, s, u, q, r, k`) such that whenever `u`
satisfies (2.7), `(M / (N + 1)) * K ≤ 1`, `(q, r)` solves (2.68), and `s ∈ [0, 1]`, for every
`k : ℕ`:
$$\nu_s\!\left((R_{1,2} - q)^{2k}\right) \le \left(\frac{64 k}{N + 1}\right)^k.$$ -/
theorem integral_interpolating_overlap_pow_le (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        ∀ (k : ℕ),
        let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
        let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P_s := (P_g.prod P_z).prod P_z'
        let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)
        let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
          (∑ j : Fin M, u (Real.sqrt s *
              ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
            Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j))) +
          ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
        ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ) - q) ^ (2 * k)
            ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) ∂P_s ≤
          (64 * (k : ℝ) / ((N : ℝ) + 1)) ^ k := by
  obtain ⟨K_der, hK_der0, h_der⟩ := exists_hasDerivAt_interpSP_abs_le_holder (Fin 2) D
  obtain ⟨K_dom, hK_dom0, h_dom⟩ := integral_interpSP_fin_two_le_two_mul_interpolating D
  let K : ℝ := max K_dom (32 * K_der)
  refine ⟨K, le_max_of_le_left hK_dom0, ?_⟩
  intro N M s hs u hd hb hα q r hq hr k
  rcases M with _ | M
  · have hr0 : r = 0 := by simp [hr]
    have hq0 : q = 0 := by simp [hq, hr0]
    dsimp only
    rw [hq0, hr0]
    exact integral_interpolating_overlap_pow_le_zero_constraints N u s k
  dsimp only
  let α : ℝ := ((M : ℝ) + 1) / ((N : ℝ) + 1)
  have hα_cast : ((M + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) = α := by push_cast; rfl
  rw [hα_cast] at hα hr
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hα_dom : α * K_dom ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_max_left K_dom (32 * K_der)) hα0).trans hα
  have hα_der : α * (32 * K_der) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_max_right K_dom (32 * K_der)) hα0).trans hα
  have hmain := integral_interpolating_partial_overlap_pow_le_succ_constraints h_der h_dom
    hs hd hb hq hr hα_dom hα_der k 0
  dsimp only at hmain
  refine le_trans (le_of_eq ?_) hmain
  refine integral_congr_ae (ae_of_all _ fun _ => integral_congr_ae (ae_of_all _ fun σ => ?_))
  dsimp only
  congr 1
  have hIci0 : (Finset.Ici (0 : Fin (N + 1))) = Finset.univ := by ext i; simp
  rw [hIci0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hL_ne : ((N : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp

/-- **The interpolating law at `s = 1` is the law of the perceptron.** At `s = 1` the energy of the
interpolation does not contain the auxiliary fields, so they integrate out, in the Gibbs measure and
in the disorder. The test function `Φ` of the replicas `R` may depend on the patterns. -/
theorem integral_interpolating_eq_integral_perceptron {N M : ℕ} {R : Type*} [Fintype R]
    (u : ℝ → ℝ) (q r : ℝ) (Φ : (Fin M → Fin (N + 1) → ℝ) → (R → Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ),
        ∫ σ : R → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ), Φ ω.1.1 (fun l => (σ l).1)
          ∂(Measure.pi fun _ : R => ((Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
            (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted fun x =>
              (∑ j : Fin M, u (Real.sqrt 1 *
                  ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
                Real.sqrt (1 - 1) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j))) +
              ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - 1) * ω.2 i * Real.sqrt r)
        ∂(((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) =
      ∫ g : Fin M → Fin (N + 1) → ℝ, ∫ τ : R → Fin (N + 1) → ℤˣ, Φ g τ
        ∂(Measure.pi fun _ : R => (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted fun τ =>
          ∑ j, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g j i * ((τ i : ℤ) : ℝ)))
        ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) := by
  have h (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :=
    integral_pi_tilted_count_prod_sum (R := R) (fun _ : Fin M => gaussianReal 0 1)
      (fun τ : Fin (N + 1) → ℤˣ =>
        ∑ j, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((τ i : ℤ) : ℝ)))
      (fun _ _ _ => (0 : ℝ)) (fun _ _ => measurable_const) (fun _ => (0 : ℝ))
      (fun _ _ _ => le_rfl) (Φ ω.1.1)
  simp only [Finset.sum_const_zero, add_zero, integral_const, probReal_univ, Real.exp_zero,
    Real.log_one, smul_eq_mul, mul_one] at h
  simp only [Real.sqrt_one, one_mul, sub_self, Real.sqrt_zero, zero_mul, mul_zero, add_zero,
    Finset.sum_const_zero, h]
  exact (integral_fun_fst (f := fun p : (Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ) =>
      ∫ τ, Φ p.1 τ ∂(Measure.pi fun _ : R => Measure.count.tilted fun τ : Fin (N + 1) → ℤˣ =>
        ∑ j, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, p.1 j i * ((τ i : ℤ) : ℝ))))).trans
    (by rw [probReal_univ, one_smul]
        exact (integral_fun_fst (f := fun g : Fin M → Fin (N + 1) → ℝ =>
          ∫ τ, Φ g τ ∂(Measure.pi fun _ : R => Measure.count.tilted fun τ : Fin (N + 1) → ℤˣ =>
            ∑ j, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g j i * ((τ i : ℤ) : ℝ))))).trans
          (by rw [probReal_univ, one_smul]))

/-- **Talagrand Theorem 2.5.1 (Eq. (2.94)) for the original perceptron (`s = 1`):**
under (2.7), `(M / (N + 1)) * K ≤ 1`, and `(q, r)` solving (2.68), for every `k : ℕ`:
$$\nu\!\left((R_{1,2} - q)^{2k}\right) \le \left(\frac{64 k}{N + 1}\right)^k.$$ -/
theorem integral_perceptron_overlap_pow_le (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        ∀ (k : ℕ),
        ∫ g : Fin M → Fin (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
            (((N : ℝ) + 1)⁻¹ * ∑ i, ((σ 0 i : ℤ) : ℝ) * ((σ 1 i : ℤ) : ℝ) - q) ^ (2 * k)
            ∂(Measure.pi fun _ : Fin 2 =>
              (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
                fun τ : Fin (N + 1) → ℤˣ =>
                  ∑ j, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g j i * ((τ i : ℤ) : ℝ)))
            ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) ≤
          (64 * (k : ℝ) / ((N : ℝ) + 1)) ^ k := by
  obtain ⟨K, hK0, hK⟩ := integral_interpolating_overlap_pow_le D
  refine ⟨K, hK0, ?_⟩
  intro N M u hd hb hα q r hq hr k
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hs1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h := hK N M hs1 hd hb hα hq hr k
  dsimp only at h
  exact (integral_interpolating_eq_integral_perceptron (N := N) (M := M) (R := Fin 2) u q r
    fun _ τ =>
    (((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ) - q) ^ (2 * k)).symm.trans_le h

/-- The `k`-th term of the exponential series with the moment bound `(64 k / L) ^ k` is at most
`(7 / 8) ^ k` when `c ≤ 1 / 200`, as `64 c e ≤ 7 / 8`. -/
private lemma pow_div_factorial_mul_moment_le {c L : ℝ} (hc : c ∈ Icc (0 : ℝ) (1 / 200))
    (hL : 0 < L) (k : ℕ) :
    (c * L) ^ k / (Nat.factorial k : ℝ) * (64 * (k : ℝ) / L) ^ k ≤ (7 / 8) ^ k := by
  have hc0 : 0 ≤ c := hc.1
  have hfac_pos : (0 : ℝ) < Nat.factorial k := by positivity
  have hL_cancel : (c * L) ^ k * (64 * (k : ℝ) / L) ^ k = (64 * c) ^ k * (k : ℝ) ^ k := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
  rw [div_mul_eq_mul_div, hL_cancel, div_le_iff₀ hfac_pos]
  have hkk : (k : ℝ) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp 1 ^ k := by
    simpa [← Real.exp_natCast_mul] using Real.pow_le_factorial_mul_exp (Nat.cast_nonneg k) k
  have h64ce : 64 * c * Real.exp 1 ≤ 7 / 8 := by
    have he3 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    nlinarith [hc.1, hc.2, Real.exp_pos 1]
  calc (64 * c) ^ k * (k : ℝ) ^ k
      ≤ (64 * c) ^ k * ((Nat.factorial k : ℝ) * Real.exp 1 ^ k) :=
        mul_le_mul_of_nonneg_left hkk (by positivity)
    _ = (64 * c * Real.exp 1) ^ k * (Nat.factorial k : ℝ) := by
        rw [mul_pow (64 * c)]; ring
    _ ≤ (7 / 8) ^ k * (Nat.factorial k : ℝ) := by gcongr

/-- **Exponential square-moment corollary of Theorem 2.5.1 (addition beyond Section 2.5):**
Given `D ∈ ℝ`, there exists `K ≥ 0` (the constant of Theorem 2.5.1) such that whenever `u` satisfies
(2.7), `(M / (N + 1)) * K ≤ 1`, `(q, r)` solves (2.68), `s ∈ [0, 1]`, and `0 ≤ c ≤ 1 / 200`
(so `64 c e ≤ 7 / 8 < 1`), the `s`-interpolating two-replica law satisfies
$$\nu_s\!\left(\exp\!\left(c (N + 1) (R_{1,2} - q)^2\right)\right) \le 8.$$ -/
theorem integral_interpolating_exp_overlap_sub_sq_le (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {s c : ℝ}, s ∈ Icc (0 : ℝ) 1 → c ∈ Icc (0 : ℝ) (1 / 200) →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
        let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
        let P_s := (P_g.prod P_z).prod P_z'
        let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)
        let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
            (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
          (∑ j : Fin M, u (Real.sqrt s *
              ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
            Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j))) +
          ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
        ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            Real.exp (c * ((N : ℝ) + 1) *
              (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ) - q) ^ 2)
            ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) ∂P_s ≤ 8 := by
  obtain ⟨K, hK0, hK⟩ := integral_interpolating_overlap_pow_le D
  refine ⟨K, hK0, ?_⟩
  intro N M s c hs hc u hd hb hα q r hq hr P_g P_z P_z' P_s μ_s E_s
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hL : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let Q (τ : Fin 2 → Fin (N + 1) → ℤˣ) : ℝ :=
    ((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ) - q
  have hcL : 0 ≤ c * ((N : ℝ) + 1) := mul_nonneg hc.1 hL.le
  refine interpFieldAvg_exp_le hu.measurable hu.le s q r
    (Y := fun τ => c * ((N : ℝ) + 1) * Q τ ^ 2) (fun τ => mul_nonneg hcL (sq_nonneg _))
    (m := fun k => (7 / 8) ^ k) (fun n => ?_) fun k => ?_
  · refine (sum_le_hasSum (Finset.range n) (fun k _ => by positivity)
      (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num))).trans_eq ?_
    norm_num
  · have hpull (τ : Fin 2 → Fin (N + 1) → ℤˣ) :
        (c * ((N : ℝ) + 1) * Q τ ^ 2) ^ k / (Nat.factorial k : ℝ) =
          (c * ((N : ℝ) + 1)) ^ k / (Nat.factorial k : ℝ) * Q τ ^ (2 * k) := by
      rw [mul_pow, ← pow_mul]; ring
    have hmom : interpFieldAvg u M s q r (fun τ => Q τ ^ (2 * k)) ≤
        (64 * (k : ℝ) / ((N : ℝ) + 1)) ^ k := hK N M hs hd hb hα hq hr k
    simp only [hpull, interpFieldAvg_const_mul]
    exact (mul_le_mul_of_nonneg_left hmom
      (div_nonneg (pow_nonneg hcL _) (Nat.cast_nonneg _))).trans
      (pow_div_factorial_mul_moment_le hc hL k)

end SpinGlasses
