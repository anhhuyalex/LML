/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpSumReplicas
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpDeriv
public import LeanMachineLearning.SpinGlasses.Gibbs.GibbsMeasureNested
public import LeanMachineLearning.SpinGlasses.RandomFieldIsing.SelfAveraging

/-!
# Guerra's interpolation for the random field Ising model

Krzakala--Zdeborová, Section 2.3. The interpolating partition function replaces the term
`m ∑ sᵢ` of the decoupled model by the mean-field interaction as `t` goes from `0` to `1`,

`Z_t(β, h; m) = ∑_σ exp (β ∑ᵢ σᵢ (hᵢ + m (1 - t)) + β t N / 2 · (∑ᵢ σᵢ / N) ^ 2)`.

* `SpinGlasses.rfimInterpolatedPartition_zero`: `Z₀ = ∏ᵢ 2 cosh (β (hᵢ + m))` (Section 2.3.1);
* `SpinGlasses.rfimInterpolatedPartition_one`: `Z₁` is `rfimPartition` (it does not depend on `m`);
* `SpinGlasses.hasDerivAt_inv_mul_log_rfimInterpolatedPartition`: the displayed computation of
  Section 2.3.2, `∂ₜ N⁻¹ log Z_t = β (⟨(m - S̄) ^ 2⟩ₜ / 2 - m ^ 2 / 2)` with `S̄ = ∑ᵢ σᵢ / N`;
* `SpinGlasses.inv_mul_sum_log_two_mul_cosh_sub_le_inv_mul_log_rfimPartition`: for `β ≥ 0` the
  square is nonnegative, so integrating in `t` gives, for every `N`, every `h` and every `m`,
  `N⁻¹ ∑ᵢ log 2 cosh (β (hᵢ + m)) - β m² / 2 ≤ N⁻¹ log Z_N`.
-/

@[expose] public section

open Filter Topology Finset

namespace SpinGlasses

/-- **The interpolating partition function** of Guerra's method (Krzakala--Zdeborová,
Section 2.3.2): `Z_t(β, h; m) = ∑_σ exp (-β ℋ_t (σ, h; m))` for
`ℋ_t = -∑ᵢ σᵢ (hᵢ + m (1 - t)) - t N / 2 · (∑ᵢ σᵢ / N) ^ 2`. -/
noncomputable def rfimInterpolatedPartition (β m t : ℝ) {N : ℕ} (h : Fin N → ℝ) : ℝ :=
  ∑ σ : Fin N → ℤˣ, Real.exp (β * ∑ i, ((σ i : ℤ) : ℝ) * (h i + m * (1 - t)) +
    β * t / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2)

variable {N : ℕ} {β m : ℝ} {h : Fin N → ℝ}

theorem rfimInterpolatedPartition_pos (t : ℝ) : 0 < rfimInterpolatedPartition β m t h :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- At `t = 0` the spins decouple (Section 2.3.1): `Z₀ = ∏ᵢ 2 cosh (β (hᵢ + m))`. -/
theorem rfimInterpolatedPartition_zero :
    rfimInterpolatedPartition β m 0 h = ∏ i, 2 * Real.cosh (β * (h i + m)) := by
  unfold rfimInterpolatedPartition
  simp only [mul_zero, zero_div, zero_mul, add_zero, sub_zero, mul_one, Finset.mul_sum]
  rw [← sum_exp_sum_units_mul_eq_prod (fun i => β * (h i + m))]
  exact Finset.sum_congr rfl fun σ _ => by congr 1; exact Finset.sum_congr rfl fun i _ => by ring

/-- At `t = 1` the interpolation is the random field Ising model, for every `m`. -/
theorem rfimInterpolatedPartition_one : rfimInterpolatedPartition β m 1 h = rfimPartition β h := by
  unfold rfimInterpolatedPartition rfimPartition
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  simp only [sub_self, mul_zero, add_zero, mul_one, Finset.mul_sum, mul_assoc]
  rw [add_comm]

/-- **The `t`-derivative of the interpolating free entropy** (Krzakala--Zdeborová,
Section 2.3.2, the displayed computation): `∂ₜ N⁻¹ log Z_t = β (⟨(m - S̄) ^ 2⟩ₜ / 2 - m ^ 2 / 2)`,
where `⟨·⟩ₜ` is the Gibbs average of the interpolating weights and `S̄ = ∑ᵢ σᵢ / N`. -/
theorem hasDerivAt_inv_mul_log_rfimInterpolatedPartition (hN : N ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => (N : ℝ)⁻¹ * Real.log (rfimInterpolatedPartition β m t h))
      (β * ((∑ σ : Fin N → ℤˣ, Real.exp (β * ∑ i, ((σ i : ℤ) : ℝ) * (h i + m * (1 - t)) +
          β * t / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2) *
            (m - (∑ i, ((σ i : ℤ) : ℝ)) / N) ^ 2) /
          rfimInterpolatedPartition β m t h / 2 - m ^ 2 / 2)) t := by
  set S : (Fin N → ℤˣ) → ℝ := fun σ => ∑ i, ((σ i : ℤ) : ℝ) with hS
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  set d : (Fin N → ℤˣ) → ℝ := fun σ => β * ∑ i, ((σ i : ℤ) : ℝ) * (h i + m) with hd
  set b : (Fin N → ℤˣ) → ℝ := fun σ => β / (2 * N) * S σ ^ 2 - β * m * S σ with hb
  have hexp : ∀ σ t, β * ∑ i, ((σ i : ℤ) : ℝ) * (h i + m * (1 - t)) +
      β * t / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 = d σ + t * b σ := fun σ t => by
    have : ∑ i, ((σ i : ℤ) : ℝ) * (h i + m * (1 - t)) =
        ∑ i, ((σ i : ℤ) : ℝ) * (h i + m) - t * m * S σ := by
      simp only [hS, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [hd, hb, this]
    ring
  have hfun : (fun t => (N : ℝ)⁻¹ * Real.log (rfimInterpolatedPartition β m t h)) =
      fun t => (N : ℝ)⁻¹ * Real.log (∑ σ, Real.exp (d σ + t * b σ)) := by
    funext t
    simp only [rfimInterpolatedPartition, hexp]
  rw [hfun]
  have h1 := (hasDerivAt_log_sum_exp_add_mul d b t).const_mul (N : ℝ)⁻¹
  convert h1 using 1
  simp only [rfimInterpolatedPartition, hexp]
  have hZ : 0 < ∑ x, Real.exp (d x + t * b x) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have key : ∀ x : Fin N → ℤˣ, Real.exp (d x + t * b x) * b x =
      N * β * (Real.exp (d x + t * b x) * (m - (∑ i, ((x i : ℤ) : ℝ)) / N) ^ 2 / 2 -
        m ^ 2 / 2 * Real.exp (d x + t * b x)) := fun x => by
    simp only [hb, hS]
    field_simp
    ring
  simp_rw [key]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  field_simp

/-- **Guerra's lower bound.** For `β ≥ 0` the right-hand side of
`hasDerivAt_inv_mul_log_rfimInterpolatedPartition` is at least `-β m ^ 2 / 2`, so
`N⁻¹ log Z₁ ≥ N⁻¹ log Z₀ - β m ^ 2 / 2`: for every `N`, every field `h` and every `m`,
`N⁻¹ ∑ᵢ log (2 cosh (β (hᵢ + m))) - β m ^ 2 / 2 ≤ N⁻¹ log Z_N`. -/
theorem inv_mul_sum_log_two_mul_cosh_sub_le_inv_mul_log_rfimPartition (hβ : 0 ≤ β) (hN : N ≠ 0) :
    (N : ℝ)⁻¹ * ∑ i, Real.log (2 * Real.cosh (β * (h i + m))) - β * m ^ 2 / 2 ≤
      (N : ℝ)⁻¹ * Real.log (rfimPartition β h) := by
  set g : ℝ → ℝ := fun t =>
    (N : ℝ)⁻¹ * Real.log (rfimInterpolatedPartition β m t h) + β * m ^ 2 / 2 * t with hg
  have hmono : Monotone g := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun t =>
      β * ((∑ σ : Fin N → ℤˣ, Real.exp (β * ∑ i, ((σ i : ℤ) : ℝ) * (h i + m * (1 - t)) +
          β * t / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2) *
            (m - (∑ i, ((σ i : ℤ) : ℝ)) / N) ^ 2) /
          rfimInterpolatedPartition β m t h / 2 - m ^ 2 / 2) + β * m ^ 2 / 2)
      (fun t => ?_) fun t => ?_
    · have hlin : HasDerivAt (fun t : ℝ => β * m ^ 2 / 2 * t) (β * m ^ 2 / 2) t := by
        simpa using (hasDerivAt_id t).const_mul (β * m ^ 2 / 2)
      exact (hasDerivAt_inv_mul_log_rfimInterpolatedPartition (β := β) (m := m) (h := h) hN
        t).add hlin
    · have hZ := rfimInterpolatedPartition_pos (β := β) (m := m) (h := h) t
      have : 0 ≤ (∑ σ : Fin N → ℤˣ, Real.exp (β * ∑ i, ((σ i : ℤ) : ℝ) * (h i + m * (1 - t)) +
          β * t / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2) *
            (m - (∑ i, ((σ i : ℤ) : ℝ)) / N) ^ 2) := Finset.sum_nonneg fun σ _ =>
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      have h2 := div_nonneg (div_nonneg this hZ.le) zero_le_two
      change 0 ≤ β * _ + β * m ^ 2 / 2
      nlinarith [mul_nonneg hβ h2]
  have h01 := hmono zero_le_one
  simp only [hg, rfimInterpolatedPartition_zero, rfimInterpolatedPartition_one, mul_zero, add_zero,
    mul_one] at h01
  rw [Real.log_prod (fun i _ => (mul_pos two_pos (Real.cosh_pos _)).ne'), Finset.mul_sum] at h01
  rw [Finset.mul_sum]
  linarith

/-- **Completing the square in the mean-field energy.** With `S = ∑ᵢ σᵢ` and `S̄ = S / N`,
`β S² / (2 N) = β m S - β N m² / 2 + (β N / 2) (S̄ - m)²`: the interaction is the tangent of
`S̄ ↦ β N S̄² / 2` at `m` (the linear term of the decoupled model) plus a square. The square is
`≥ 0` in Guerra's lower bound and `≤ δ²` in `exp_rfim_weight_le`. -/
theorem mean_field_energy_eq (hN : N ≠ 0) (β m S : ℝ) :
    β / (2 * N) * S ^ 2 = β * m * S - β * N * m ^ 2 / 2 + β * N / 2 * (S / N - m) ^ 2 := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  field_simp
  ring

/-- **One Gibbs weight is dominated by that of a decoupled model.** If the magnetization of `σ` is
within `δ` of `m`, then `exp (-β H (σ, h)) ≤ exp (β N δ² / 2) · exp (-β N m² / 2) ·
exp (β ∑ᵢ σᵢ (hᵢ + m))`. -/
theorem exp_rfim_weight_le (hβ : 0 ≤ β) (hN : N ≠ 0) (σ : Fin N → ℤˣ) {m δ : ℝ}
    (hσ : |(∑ i, ((σ i : ℤ) : ℝ)) / N - m| ≤ δ) :
    Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + ∑ i, β * ((σ i : ℤ) : ℝ) * h i) ≤
      Real.exp (β * N * δ ^ 2 / 2) * (Real.exp (-(β * N * m ^ 2 / 2)) *
        Real.exp (β * ∑ i, ((σ i : ℤ) : ℝ) * (h i + m))) := by
  set S : ℝ := ∑ i, ((σ i : ℤ) : ℝ) with hS
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hq : (S / N - m) ^ 2 ≤ δ ^ 2 := by
    have := sq_le_sq' (abs_le.1 hσ).1 (abs_le.1 hσ).2
    simpa [sq_abs] using this
  have hlin : ∑ i, ((σ i : ℤ) : ℝ) * (h i + m) = ∑ i, ((σ i : ℤ) : ℝ) * h i + m * S := by
    simp only [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsum : ∑ i, β * ((σ i : ℤ) : ℝ) * h i = β * ∑ i, ((σ i : ℤ) : ℝ) * h i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : β * N / 2 * (S / N - m) ^ 2 ≤ β * N / 2 * δ ^ 2 :=
    mul_le_mul_of_nonneg_left hq (by positivity)
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [mean_field_energy_eq hN β m S, hsum, hlin]
  nlinarith [h3]

/-- **Upper bound by a finite family of decoupled models.** Let `m j` (`j ∈ ι`, finite) be a
`δ`-net of `[-1, 1]`. Writing `(∑ σᵢ) ^ 2 / N = N S̄ ^ 2` and
`S̄ ^ 2 ≤ δ ^ 2 + 2 m_j S̄ - m_j ^ 2` for the nearest `m_j`, each Gibbs weight is dominated by
that of a decoupled model with field `m_j`; summing,
`log Z_N ≤ β N δ ^ 2 / 2 + log ∑ⱼ exp (∑ᵢ log 2 cosh (β (hᵢ + m_j)) - β N m_j ^ 2 / 2)`.
This is the reverse of Guerra's bound
`inv_mul_sum_log_two_mul_cosh_sub_le_inv_mul_log_rfimPartition` and holds for every field `h`. -/
theorem log_rfimPartition_le {ι : Type*} [Fintype ι] (hβ : 0 ≤ β) (hN : 0 < N)
    (m : ι → ℝ) {δ : ℝ} (hδ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∃ j, |s - m j| ≤ δ) :
    Real.log (rfimPartition β h) ≤ β * N * δ ^ 2 / 2 + Real.log (∑ j,
      Real.exp (∑ i, Real.log (2 * Real.cosh (β * (h i + m j))) - β * N * m j ^ 2 / 2)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have : Nonempty ι := by
    obtain ⟨j, -⟩ := hδ (-1) (by simp)
    exact ⟨j⟩
  have hprod : ∀ j, ∏ i, 2 * Real.cosh (β * (h i + m j)) =
      Real.exp (∑ i, Real.log (2 * Real.cosh (β * (h i + m j)))) := fun j => by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => (Real.exp_log (mul_pos two_pos (Real.cosh_pos _))).symm
  have hterm : ∀ j, ∑ σ : Fin N → ℤˣ, Real.exp (β * ∑ i, ((σ i : ℤ) : ℝ) * (h i + m j)) =
      Real.exp (∑ i, Real.log (2 * Real.cosh (β * (h i + m j)))) := fun j => by
    rw [← hprod, ← sum_exp_sum_units_mul_eq_prod (fun i => β * (h i + m j))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hZ : rfimPartition β h ≤ Real.exp (β * N * δ ^ 2 / 2) * ∑ j,
      Real.exp (∑ i, Real.log (2 * Real.cosh (β * (h i + m j))) - β * N * m j ^ 2 / 2) := by
    calc rfimPartition β h
        ≤ ∑ σ : Fin N → ℤˣ, Real.exp (β * N * δ ^ 2 / 2) * ∑ j,
            Real.exp (-(β * N * m j ^ 2 / 2)) * Real.exp (β * ∑ i, ((σ i : ℤ) : ℝ) *
              (h i + m j)) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          obtain ⟨j, hj⟩ := hδ _ (by
            simpa [Fintype.card_fin] using sum_spins_div_card_mem_Icc σ)
          refine (exp_rfim_weight_le hβ hN.ne' σ hj).trans (mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j => Real.exp (-(β * N * m j ^ 2 / 2)) *
              Real.exp (β * ∑ i, ((σ i : ℤ) : ℝ) * (h i + m j)))
              (fun _ _ => by positivity) (Finset.mem_univ j)) (Real.exp_pos _).le)
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, hterm, ← Real.exp_add]
          congr 1
          ring
  have hZpos : 0 < rfimPartition β h := by
    rw [← rfimInterpolatedPartition_one (m := 0)]
    exact rfimInterpolatedPartition_pos 1
  calc Real.log (rfimPartition β h)
      ≤ Real.log (Real.exp (β * N * δ ^ 2 / 2) * ∑ j,
          Real.exp (∑ i, Real.log (2 * Real.cosh (β * (h i + m j))) - β * N * m j ^ 2 / 2)) :=
        Real.log_le_log hZpos hZ
    _ = _ := by
        rw [Real.log_mul (Real.exp_pos _).ne' (Finset.sum_pos (fun _ _ => Real.exp_pos _)
          Finset.univ_nonempty).ne', Real.log_exp]

end SpinGlasses
