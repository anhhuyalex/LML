/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.LogPartitionPowerMoments

/-!
# Integration by parts in the external field, with a power of the free energy

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.5, proof of
Eqs. (2.107)--(2.108).

`integral_interpolating_external_field_ibp_pow` integrates by parts in the Gaussians of the external
field `√(1 - s) z' √r` of the `s`-interpolating Hamiltonian. It treats the Gibbs average of the
field times the power `(A(s, ω) - a)^m` of the centered free energy. The power gives one more term,
with the overlap `R₁₂` and the power `m - 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

private lemma interp_external_field_ibp_pow_coord
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    (q r s a : ℝ) (m : ℕ)
    (gz : (Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) (i : Fin (N + 1)) :
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let E_s (z' : Fin (N + 1) → ℝ) (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (Real.sqrt s *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ j, gz.1 k j * ((x.1 j : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * gz.2 k + Real.sqrt (1 - q) * x.2 k))) +
      ∑ j : Fin (N + 1), ((x.1 j : ℤ) : ℝ) * Real.sqrt (1 - s) * z' j * Real.sqrt r
    let A_z' (z' : Fin (N + 1) → ℝ) : ℝ :=
      ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s z' x) ∂μ_s)
    ∫ z', z' i * ((∫ x, ((x.1 i : ℤ) : ℝ) ∂(μ_s.tilted (E_s z'))) * (A_z' z' - a) ^ m) ∂P_z' =
      (Real.sqrt (1 - s) * Real.sqrt r) *
        ∫ z', ((1 - ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)
            ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s z'))) * (A_z' z' - a) ^ m +
          (m : ℝ) * ((N : ℝ) + 1)⁻¹ *
            (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
              (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)
              ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s z'))) *
            (A_z' z' - a) ^ (m - 1)) ∂P_z' := by
  intro P_z' μ_s E_s A_z'
  have hB_le : ∀ x, u x ≤ B := fun x => le_of_abs_le (hB x)
  let c : ℝ := Real.sqrt (1 - s) * Real.sqrt r
  let D_gz (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
    ∑ k : Fin M, u (Real.sqrt s *
        ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ j, gz.1 k j * ((x.1 j : ℤ) : ℝ)) +
      Real.sqrt (1 - s) * (Real.sqrt q * gz.2 k + Real.sqrt (1 - q) * x.2 k))
  let X_i (j : Fin (N + 1)) (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
    c * ((x.1 j : ℤ) : ℝ)
  have hDm : Measurable D_gz := Finset.measurable_sum _ fun k _ => hu.comp (by fun_prop)
  have hDb (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : |D_gz x| ≤ M * |B| :=
    (Finset.abs_sum_le_card_mul_of_abs_le _ fun _ => (hB _).trans (le_abs_self B)).trans_eq
      (by simp)
  have hXm (j : Fin (N + 1)) : Measurable (X_i j) := by dsimp only [X_i]; fun_prop
  have hXb (j : Fin (N + 1)) (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : |X_i j x| ≤ c := by
    dsimp only [X_i, c]; rw [abs_mul, abs_of_nonneg (by positivity), abs_unit_intCast,
      mul_one]
  have hE_eq (z' : Fin (N + 1) → ℝ) (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) :
      E_s z' x = D_gz x + ∑ j : Fin (N + 1), z' j * X_i j x := by
    dsimp only [E_s, D_gz, X_i, c]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  have hZ_gauss : HasGaussianLaw (fun (z' : Fin (N + 1) → ℝ) (j : Fin (N + 1)) => z' j) P_z' :=
    IsGaussian.hasGaussianLaw_id
  have hZ_mean (j : Fin (N + 1)) : ∫ z' : Fin (N + 1) → ℝ, z' j ∂P_z' = 0 :=
    integral_pi_gaussianReal_coord j
  have hZ_cov (j l : Fin (N + 1)) :
      ∫ z' : Fin (N + 1) → ℝ, z' j * z' l ∂P_z' = if j = l then 1 else 0 :=
    integral_pi_gaussianReal_coord_mul j l
  have hν (z' : Fin (N + 1) → ℝ) :
      μ_s.tilted (fun x => D_gz x + ∑ k, z' k * X_i k x) = μ_s.tilted (E_s z') :=
    congrArg _ (funext fun x => (hE_eq z' x).symm)
  have hZ_part_eq (z' : Fin (N + 1) → ℝ) : ((N : ℝ) + 1)⁻¹ *
      Real.log (∫ x, Real.exp (D_gz x + ∑ k, z' k * X_i k x) ∂μ_s) = A_z' z' := by
    dsimp only [A_z']; simp_rw [hE_eq z']
  obtain ⟨hGd, hGder, hGb, hGdb⟩ :=
    differentiable_and_exp_le_shift_pow 0 a ((N : ℝ) + 1) (by positivity) m
  have hstein := integral_mul_integral_tilted_linear_mul_comp_log_eq_sum (μ := μ_s) (P := P_z')
    hZ_gauss hZ_mean i hDm hXm
    (Y := fun x => ((x.1 i : ℤ) : ℝ)) (by fun_prop)
    hDb hXb (fun _ => (abs_unit_intCast _).le)
    hGd (cG := 1) (cG' := 1)
    (fun t => by simpa only [one_mul] using hGb t)
    (fun t => by simpa only [one_mul] using hGdb t)
  simp only [zero_add, hZ_cov i, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, hν, hZ_part_eq] at hstein
  rw [hstein, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z' => ?_)
  dsimp only
  have hprob : IsProbabilityMeasure (μ_s.tilted (E_s z')) :=
    isProbabilityMeasure_tilted_interpEnergy (L := N + 1) hu hB_le s q r (gz, z')
  have hsq_x : (∫ x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
      ((x.1 i : ℤ) : ℝ) * X_i i x ∂(μ_s.tilted (E_s z'))) = c := by
    have hpt_x (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) :
        ((x.1 i : ℤ) : ℝ) * X_i i x = c := by
      dsimp only [X_i]
      have h1 : ((x.1 i : ℤ) : ℝ) ^ 2 = 1 := Int.units_cast_sq _
      linear_combination c * h1
    simp_rw [hpt_x]; simp
  have hlin_x : (∫ x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
      X_i i x ∂(μ_s.tilted (E_s z'))) =
      c * ∫ x, ((x.1 i : ℤ) : ℝ) ∂(μ_s.tilted (E_s z')) :=
    integral_const_mul c _
  have htwo_rep :
      (∫ x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
        ((x.1 i : ℤ) : ℝ) ∂(μ_s.tilted (E_s z'))) ^ 2 =
      ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
        (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)
        ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s z')) := by
    rw [sq]
    exact (integral_pi_fin_two_mul_fun (μ_s.tilted (E_s z'))
      (fun x => ((x.1 i : ℤ) : ℝ)) (fun x => ((x.1 i : ℤ) : ℝ))).symm
  have hdG := (hGder (Real.log (∫ x, Real.exp (D_gz x + ∑ k, z' k * X_i k x) ∂μ_s))).deriv
  simp only [zero_add, hZ_part_eq] at hdG
  rw [hdG, hsq_x, hlin_x]
  generalize (∫ x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
    ((x.1 i : ℤ) : ℝ) ∂(μ_s.tilted (E_s z'))) = m_i at htwo_rep ⊢
  rw [← htwo_rep]
  dsimp only [c]; ring

/-- **Integration by parts in the external field:** the term of the external field in the derivative
of the `(m + 1)`-st centered power is an average of `1 - R₁₂` and, from the derivative of the power,
of `R₁₂`. -/
theorem integral_interpolating_external_field_ibp_pow
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    (q : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (a : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (m : ℕ) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (Real.sqrt s *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k))) +
      ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    let A (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
      ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s ω x) ∂μ_s)
    ((N : ℝ) + 1)⁻¹ *
        ∫ ω, (∫ x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
          (1 / (2 * Real.sqrt (1 - s))) *
            (∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r)
          ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m ∂P =
      (r / 2) * ∫ ω,
        ((1 - ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ))
            ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) * (A ω - a) ^ m +
          (m : ℝ) * ((N : ℝ) + 1)⁻¹ *
            (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
              (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ))
              ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
            (A ω - a) ^ (m - 1)) ∂P := by
  intro P_g P_z P_z' P μ_s E_s A
  have hB_le : ∀ x, u x ≤ B := fun x => le_of_abs_le (hB x)
  let c : ℝ := Real.sqrt (1 - s) * Real.sqrt r
  have hEm_joint := measurable_interpEnergy_joint (L := N + 1) (M := M) hu s q r
  have hprob_ω (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
      IsProbabilityMeasure (μ_s.tilted (E_s ω)) :=
    isProbabilityMeasure_tilted_interpEnergy (L := N + 1) hu hB_le s q r ω
  obtain ⟨hm_log, -⟩ := measurable_and_abs_log_interpPartition_le (N := N) (M := M) hu hB q r hs0
  have hAm : Measurable A := hm_log.const_mul _
  have hA_mem (p : ℕ) : MemLp (fun ω => A ω - a) ((p : ℕ) : ℝ≥0) P :=
    (memLp_interp_log_partition_and_deriv (N := N) (M := M) hu hB (D₁ := 0)
      q r a 1 hs0 ((p : ℕ) : ℝ≥0)).2.2
  let L_i (i : Fin (N + 1))
      (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
    ω.2 i * ((∫ x, ((x.1 i : ℤ) : ℝ) ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m)
  have hLi_int (i : Fin (N + 1)) : Integrable (L_i i) P := by
    have hspin_p : Measurable fun p :
        (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
          ((Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) => ((p.2.1 i : ℤ) : ℝ) :=
      measurable_units_cast.comp ((measurable_pi_apply i).comp
        (measurable_fst.comp measurable_snd))
    have hLm : Measurable (L_i i) :=
      ((measurable_pi_apply i).comp measurable_snd).mul
        ((measurable_integral_tilted_dep hEm_joint hspin_p).mul ((hAm.sub_const a).pow_const m))
    have hdom_i : Integrable
        (fun ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ) =>
          |ω.2 i| * (A ω - a) ^ m) P :=
      MemLp.integrable_mul_pow (memLp_abs_snd_interpDisorder N M i 2) m (hA_mem (2 * m))
    have hdom_abs : Integrable
        (fun ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ) =>
          |ω.2 i| * |A ω - a| ^ m) P :=
      hdom_i.abs.congr (ae_of_all _ fun _ => by simp only [abs_mul, abs_abs, abs_pow])
    refine hdom_abs.mono' hLm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have := hprob_ω ω
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    calc |ω.2 i| * (|∫ x, ((x.1 i : ℤ) : ℝ) ∂(μ_s.tilted (E_s ω))| * |A ω - a| ^ m)
        ≤ |ω.2 i| * (1 * |A ω - a| ^ m) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (abs_integral_le_of_forall_abs_le _ fun _ => (abs_unit_intCast _).le)
            (by positivity)) (abs_nonneg _)
      _ = |ω.2 i| * |A ω - a| ^ m := by ring
  let Q_i (i : Fin (N + 1))
      (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
    ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
      (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)
      ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))
  have hQi_m (i : Fin (N + 1)) : Measurable (Q_i i) := by
    let G_i (_ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)
    have hGm : Measurable fun p :
        (((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) ×
          (Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) => G_i p.1 p.2 := by
      have h0 : Measurable fun σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ) =>
          (((σ 0).1 i : ℤ) : ℝ) :=
        measurable_units_cast.comp ((measurable_pi_apply i).comp
          (measurable_fst.comp (measurable_pi_apply 0)))
      have h1 : Measurable fun σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ) =>
          (((σ 1).1 i : ℤ) : ℝ) :=
        measurable_units_cast.comp ((measurable_pi_apply i).comp
          (measurable_fst.comp (measurable_pi_apply 1)))
      exact (h0.mul h1).comp measurable_snd
    exact measurable_integral_pi_tilted (μ := μ_s) hEm_joint hGm
  have hQi_bd (i : Fin (N + 1))
      (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
      |Q_i i ω| ≤ 1 := by
    have := hprob_ω ω
    exact abs_integral_le_of_forall_abs_le _ fun _ => by
      rw [abs_mul, abs_unit_intCast, abs_unit_intCast, mul_one]
  let R_i (i : Fin (N + 1))
      (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
    (1 - Q_i i ω) * (A ω - a) ^ m +
      (m : ℝ) * ((N : ℝ) + 1)⁻¹ * Q_i i ω * (A ω - a) ^ (m - 1)
  have hRi_int (i : Fin (N + 1)) : Integrable (R_i i) P := by
    have h1 : Integrable (fun ω => (1 - Q_i i ω) * (A ω - a) ^ m) P := by
      have hmem : MemLp (fun ω => 1 - Q_i i ω) 2 P :=
        MemLp.of_bound (measurable_const.sub (hQi_m i)).aestronglyMeasurable 2
          (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs]
            exact (abs_sub _ _).trans (by rw [abs_one]; linarith [hQi_bd i ω]))
      exact MemLp.integrable_mul_pow hmem m (hA_mem (2 * m))
    have h2 : Integrable
        (fun ω => ((m : ℝ) * ((N : ℝ) + 1)⁻¹ * Q_i i ω) * (A ω - a) ^ (m - 1)) P := by
      have hmem : MemLp (fun ω => (m : ℝ) * ((N : ℝ) + 1)⁻¹ * Q_i i ω) 2 P :=
        (MemLp.of_bound (hQi_m i).aestronglyMeasurable 1
          (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hQi_bd i ω)).const_mul _
      exact MemLp.integrable_mul_pow hmem (m - 1) (hA_mem (2 * (m - 1)))
    exact h1.add h2
  have hibp_full (i : Fin (N + 1)) :
      ∫ ω, L_i i ω ∂P = c * ∫ ω, R_i i ω ∂P := by
    dsimp only [P]
    rw [integral_prod _ (hLi_int i)]
    have heq_fub : ∀ᵐ gz ∂(P_g.prod P_z),
        ∫ z', L_i i (gz, z') ∂P_z' = c * ∫ z', R_i i (gz, z') ∂P_z' :=
      ae_of_all _ fun gz => interp_external_field_ibp_pow_coord hu hB q r s a m gz i
    rw [integral_congr_ae heq_fub, integral_const_mul, ← integral_prod (R_i i) (hRi_int i)]
  have hlhs_rw :
      (∫ ω, (∫ x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
        (1 / (2 * Real.sqrt (1 - s))) *
          (∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r)
        ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m ∂P) =
      (Real.sqrt r / (2 * Real.sqrt (1 - s))) * ∑ i : Fin (N + 1), ∫ ω, L_i i ω ∂P := by
    have hpt_ω (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) :
        (∫ x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
          (1 / (2 * Real.sqrt (1 - s))) *
            (∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r)
          ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m =
        (Real.sqrt r / (2 * Real.sqrt (1 - s))) * ∑ i : Fin (N + 1), L_i i ω := by
      have := hprob_ω ω
      rw [integral_const_mul]
      have h_in (i : Fin (N + 1)) :
          Integrable (fun x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ) =>
            ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r) (μ_s.tilted (E_s ω)) :=
        Integrable.of_bound (by fun_prop) (|ω.2 i| * Real.sqrt r) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_unit_intCast, one_mul,
            abs_of_nonneg (Real.sqrt_nonneg _)])
      rw [integral_finsetSum _ fun i _ => h_in i]
      have h_term (i : Fin (N + 1)) :
          (∫ x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r ∂(μ_s.tilted (E_s ω))) =
          Real.sqrt r * (ω.2 i * ∫ x, ((x.1 i : ℤ) : ℝ) ∂(μ_s.tilted (E_s ω))) := by
        have hpt_x (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) :
            ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r =
            (Real.sqrt r * ω.2 i) * ((x.1 i : ℤ) : ℝ) := by ring
        simp_rw [hpt_x]
        rw [integral_const_mul]; ring
      simp_rw [h_term, ← Finset.mul_sum]
      dsimp only [L_i]
      have hsum_eq : (∑ i : Fin (N + 1),
          ω.2 i * ((∫ x, ((x.1 i : ℤ) : ℝ) ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m)) =
        (∑ i : Fin (N + 1),
          ω.2 i * ∫ x, ((x.1 i : ℤ) : ℝ) ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum_eq]; ring
    simp_rw [hpt_ω]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hLi_int i]
  have hrhs_rw :
      ((N : ℝ) + 1)⁻¹ * (∑ i : Fin (N + 1), ∫ ω, R_i i ω ∂P) =
      ∫ ω,
        ((1 - ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ))
            ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) * (A ω - a) ^ m +
          (m : ℝ) * ((N : ℝ) + 1)⁻¹ *
            (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
              (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ))
              ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
            (A ω - a) ^ (m - 1)) ∂P := by
    rw [← integral_finsetSum _ fun i _ => hRi_int i, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only [R_i]
    have hR_sum :
        (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
          (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ))
          ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) =
        ((N : ℝ) + 1)⁻¹ * ∑ i : Fin (N + 1), Q_i i ω := by
      have := hprob_ω ω
      have hin_i (i : Fin (N + 1)) :
          Integrable (fun σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ) =>
            (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ))
            (Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω)) := by
        have hm : Measurable fun σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ) =>
            (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ) :=
          (measurable_units_cast.comp ((measurable_pi_apply i).comp
            (measurable_fst.comp (measurable_pi_apply 0)))).mul
          (measurable_units_cast.comp ((measurable_pi_apply i).comp
            (measurable_fst.comp (measurable_pi_apply 1))))
        exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun _ => by
          rw [Real.norm_eq_abs, abs_mul, abs_unit_intCast, abs_unit_intCast,
            mul_one])
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => hin_i i]
    rw [hR_sum]
    have hL : ((N : ℝ) + 1) ≠ 0 := by positivity
    have hsum_sub : (∑ i : Fin (N + 1),
        ((1 - Q_i i ω) * (A ω - a) ^ m +
          (m : ℝ) * ((N : ℝ) + 1)⁻¹ * Q_i i ω * (A ω - a) ^ (m - 1))) =
      (((N : ℝ) + 1) - ∑ i : Fin (N + 1), Q_i i ω) * (A ω - a) ^ m +
        (m : ℝ) * ((N : ℝ) + 1)⁻¹ * (∑ i : Fin (N + 1), Q_i i ω) * (A ω - a) ^ (m - 1) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 : (∑ i : Fin (N + 1), (m : ℝ) * ((N : ℝ) + 1)⁻¹ * Q_i i ω * (A ω - a) ^ (m - 1)) =
          (m : ℝ) * ((N : ℝ) + 1)⁻¹ * (∑ i : Fin (N + 1), Q_i i ω) * (A ω - a) ^ (m - 1) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [h2]; push_cast; ring
    rw [hsum_sub]
    generalize (∑ i : Fin (N + 1), Q_i i ω) = SQ
    field_simp
  rw [hlhs_rw]
  simp_rw [hibp_full, ← Finset.mul_sum]
  have h1s_ne : Real.sqrt (1 - s) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hs1)).ne'
  have hsr : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0
  have hL : ((N : ℝ) + 1) ≠ 0 := by positivity
  rw [← hrhs_rw]
  dsimp only [c]
  generalize (∑ x : Fin (N + 1), ∫ ω, R_i x ω ∂P) = SR
  field_simp
  linear_combination SR * hsr

end SpinGlasses
