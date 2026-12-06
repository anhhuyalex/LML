/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Gaussian.GaussianInterpolationReplica
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.ApproxSignIBP
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairBridge

/-!
# Three derivatives of a replica average along an affine tilt

On a finite configuration space `α`, let `⟨·⟩_x` be the `R`-replica average for the energy
`f₀ + x U`, and let `Ψ_x = Ψ₀ + x Ψ₁` be an observable affine in `x`. With
`m(x) = ⟨U⟩_x`, the centred moments `c_j(x) = ⟨(U - m(x))^j⟩_x` (one replica) and
`V_x(σ) = ∑_r U(σ_r) - |R| m(x)`,

* `Q'(x) = ⟨Ψ_x V_x + Ψ₁⟩_x`,
* `Q''(x) = ⟨Ψ_x (V_x² - |R| c₂) + 2 Ψ₁ V_x⟩_x`,
* `Q'''(x) = ⟨Ψ_x (V_x³ - 3 |R| c₂ V_x - |R| c₃) + 3 Ψ₁ (V_x² - |R| c₂)⟩_x`,

where `Q(x) = ⟨Ψ_x⟩_x`. This is the cumulant calculus behind the error term (4.210) of
Talagrand's approximate integration by parts in a sign variable (Section 4.6):
`abs_integral_units_mul_integral_pi_count_tilted_affine_sub_le` combines it with
`norm_integral_units_smul_sub_integral_le`. For a standard Gaussian parameter the same first
derivative gives exact integration by parts,
`integral_gaussianReal_mul_integral_pi_count_tilted_affine` (`E z Q(z) = E Q'(z)`).

When the observable is itself a replica covariance `⟨β Ψ W + F⟩` over `|R| + 1` replicas, with
`W = ∑_r X(σ_r) - |R| X(σ_*)`, the first derivative in the direction `X` is a double replica
difference; `integral_pi_option_replicaDiff_affine_eq` writes it with `replicaPairAverage` and
`replicaDiff` (the main terms of Talagrand's Section 4.6 before summation over directions).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

variable {α R : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α] [Nonempty α]

/-- **One-replica derivative along a path of energies, moving observable.** -/
theorem hasDerivAt_integral_count_tilted_path_moving (g : ℝ → α → ℝ) (g' : α → ℝ)
    (f : ℝ → α → ℝ) (f' : α → ℝ) (t : ℝ) (hg : ∀ a, HasDerivAt (fun s => g s a) (g' a) t)
    (hf : ∀ a, HasDerivAt (fun s => f s a) (f' a) t) :
    HasDerivAt (fun s => ∫ a, g s a ∂(Measure.count.tilted (f s)))
      (∫ a, g t a * (f' a - ∫ b, f' b ∂(Measure.count.tilted (f t))) +
        g' a ∂(Measure.count.tilted (f t))) t := by
  have h := hasDerivAt_integral_pi_count_tilted_path_moving (R := Unit)
    (fun s σ => g s (σ ())) (fun σ => g' (σ ())) f f' t (fun σ => hg (σ ())) hf
  have e : ∀ (s : ℝ) (φ : α → ℝ), ∫ σ : Unit → α, φ (σ ())
      ∂(Measure.pi fun _ : Unit => Measure.count.tilted (f s)) =
      ∫ a, φ a ∂(Measure.count.tilted (f s)) := fun s φ =>
    integral_pi_eval _ () φ (measurable_of_finite φ).aestronglyMeasurable
  simp only [Fintype.sum_unique, Fintype.card_unique, Nat.cast_one, one_mul] at h
  rw [e t (fun a => g t a * (f' a - ∫ b, f' b ∂(Measure.count.tilted (f t)))), e t g',
    ← integral_add Integrable.of_finite Integrable.of_finite] at h
  convert h using 2 with s
  exact (e s (g s)).symm

variable [Fintype R]

/-- **Three derivatives of a replica average along an affine tilt.** For the energy `f₀ + x U` and
the observable `Ψ₀ + x Ψ₁` (notation of the module docstring), the replica average and its first
two derivatives are differentiable with the stated cumulant formulas. -/
theorem hasDerivAt_integral_pi_count_tilted_affine (f₀ U : α → ℝ) (Ψ₀ Ψ₁ : (R → α) → ℝ)
    (x : ℝ) :
    let ν : ℝ → Measure (R → α) := fun y =>
      Measure.pi fun _ : R => Measure.count.tilted fun a => f₀ a + y * U a
    let m : ℝ → ℝ := fun y => ∫ a, U a ∂(Measure.count.tilted fun a => f₀ a + y * U a)
    let c : ℕ → ℝ → ℝ := fun j y =>
      ∫ a, (U a - m y) ^ j ∂(Measure.count.tilted fun a => f₀ a + y * U a)
    let V : ℝ → (R → α) → ℝ := fun y σ => ∑ r, U (σ r) - Fintype.card R * m y
    HasDerivAt (fun y => ∫ σ, Ψ₀ σ + y * Ψ₁ σ ∂(ν y))
        (∫ σ, (Ψ₀ σ + x * Ψ₁ σ) * V x σ + Ψ₁ σ ∂(ν x)) x ∧
      HasDerivAt (fun y => ∫ σ, (Ψ₀ σ + y * Ψ₁ σ) * V y σ + Ψ₁ σ ∂(ν y))
        (∫ σ, (Ψ₀ σ + x * Ψ₁ σ) * (V x σ ^ 2 - Fintype.card R * c 2 x) +
          2 * Ψ₁ σ * V x σ ∂(ν x)) x ∧
      HasDerivAt (fun y => ∫ σ, (Ψ₀ σ + y * Ψ₁ σ) * (V y σ ^ 2 - Fintype.card R * c 2 y) +
          2 * Ψ₁ σ * V y σ ∂(ν y))
        (∫ σ, (Ψ₀ σ + x * Ψ₁ σ) *
            (V x σ ^ 3 - 3 * Fintype.card R * c 2 x * V x σ - Fintype.card R * c 3 x) +
          3 * Ψ₁ σ * (V x σ ^ 2 - Fintype.card R * c 2 x) ∂(ν x)) x := by
  intro ν m c V
  have hf : ∀ y a, HasDerivAt (fun s => f₀ a + s * U a) (U a) y := fun y a => by
    simpa using ((hasDerivAt_id y).mul_const (U a)).const_add (f₀ a)
  -- the centred first moment vanishes
  have hc1 : ∀ y, c 1 y = 0 := fun y => by
    simp only [c, pow_one]
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const]
    simp [m]
  -- derivatives of the one-replica mean and of the centred second moment
  have hm : ∀ y, HasDerivAt m (c 2 y) y := fun y => by
    have h := hasDerivAt_integral_count_tilted_path_moving (fun _ => U) (fun _ => 0)
      (fun s a => f₀ a + s * U a) U y (fun a => hasDerivAt_const y (U a)) (hf y)
    simp only [add_zero] at h
    convert h using 1
    have e : ∀ a, (U a - m y) ^ 2 = U a * (U a - m y) - m y * (U a - m y) := fun a => by ring
    simp only [c, e]
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul]
    have := hc1 y
    simp only [c, pow_one] at this
    rw [this, mul_zero, sub_zero]
  have hc2' : HasDerivAt (c 2) (c 3 x) x := by
    have h := hasDerivAt_integral_count_tilted_path_moving (fun s a => (U a - m s) ^ 2)
      (fun a => 2 * (U a - m x) * (-(c 2 x)))
      (fun s a => f₀ a + s * U a) U x (fun a => by
        convert ((hasDerivAt_const x (U a)).fun_sub (hm x)).fun_pow 2 using 1
        simp only [Nat.cast_ofNat, zero_sub]
        ring) (hf x)
    convert h using 1
    have e : ∀ a, (U a - m x) ^ 2 * (U a - ∫ b, U b ∂(Measure.count.tilted fun a =>
        f₀ a + x * U a)) + 2 * (U a - m x) * -c 2 x =
        (U a - m x) ^ 3 + (-2 * c 2 x) * (U a - m x) ^ 1 := fun a => by simp only [m]; ring
    simp only [e]
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
    have := hc1 x
    simp only [c] at this ⊢
    rw [this, mul_zero, add_zero]
  -- one replica-derivative step: `d/dy ⟨Φ_y⟩_y = ⟨Φ_x V_x + Φ'⟩_x`
  have key : ∀ (Φ : ℝ → (R → α) → ℝ) (Φ' : (R → α) → ℝ),
      (∀ σ, HasDerivAt (fun y => Φ y σ) (Φ' σ) x) →
      HasDerivAt (fun y => ∫ σ, Φ y σ ∂(ν y)) (∫ σ, Φ x σ * V x σ + Φ' σ ∂(ν x)) x :=
    fun Φ Φ' hΦ => by
      have h := hasDerivAt_integral_pi_count_tilted_path_moving Φ Φ'
        (fun s a => f₀ a + s * U a) U x hΦ (hf x)
      rw [← integral_add Integrable.of_finite Integrable.of_finite] at h
      exact h
  have hV : ∀ σ, HasDerivAt (fun y => V y σ) (-(Fintype.card R * c 2 x)) x := fun σ => by
    simpa using ((hm x).const_mul (Fintype.card R : ℝ)).const_sub (∑ r, U (σ r))
  have hΨ : ∀ σ, HasDerivAt (fun y => Ψ₀ σ + y * Ψ₁ σ) (Ψ₁ σ) x := fun σ => by
    simpa using ((hasDerivAt_id x).mul_const (Ψ₁ σ)).const_add (Ψ₀ σ)
  refine ⟨key _ _ hΨ, ?_, ?_⟩
  · have h := key (fun y σ => (Ψ₀ σ + y * Ψ₁ σ) * V y σ + Ψ₁ σ)
      (fun σ => Ψ₁ σ * V x σ + (Ψ₀ σ + x * Ψ₁ σ) * -(Fintype.card R * c 2 x))
      (fun σ => ((hΨ σ).fun_mul (hV σ)).add_const (Ψ₁ σ))
    convert h using 2
    funext σ
    ring
  · have h := key (fun y σ => (Ψ₀ σ + y * Ψ₁ σ) * (V y σ ^ 2 - Fintype.card R * c 2 y) +
        2 * Ψ₁ σ * V y σ)
      (fun σ => Ψ₁ σ * (V x σ ^ 2 - Fintype.card R * c 2 x) + (Ψ₀ σ + x * Ψ₁ σ) *
        (2 * V x σ * -(Fintype.card R * c 2 x) - Fintype.card R * c 3 x) +
        2 * Ψ₁ σ * -(Fintype.card R * c 2 x))
      (fun σ => by
        have h2 := (hV σ).fun_pow 2
        have h3 := hc2'.const_mul (Fintype.card R : ℝ)
        have := ((hΨ σ).fun_mul (h2.fun_sub h3)).fun_add ((hV σ).const_mul (2 * Ψ₁ σ))
        convert this using 1
        simp only [Nat.cast_ofNat]
        ring)
    convert h using 2
    funext σ
    ring

/-- **Approximate integration by parts in a sign variable for an affine tilt (Talagrand
(4.199)–(4.200)).** With `Q(x) = ⟨Ψ₀ + x Ψ₁⟩_x` and `Q'(x) = ⟨Ψ_x V_x + Ψ₁⟩_x` as in
`hasDerivAt_integral_pi_count_tilted_affine`, for a uniform sign `η`,
`|E η Q(η) - E Q'(η)| ≤ C / 3` whenever, for `|x| ≤ 1`,
`⟨|Ψ_x| (|V_x|³ + 3 |R| c₂ |V_x| + |R| |c₃|) + 3 |Ψ₁| (V_x² + |R| c₂)⟩_x ≤ C`. -/
theorem abs_integral_units_mul_integral_pi_count_tilted_affine_sub_le (f₀ U : α → ℝ)
    (Ψ₀ Ψ₁ : (R → α) → ℝ) {C : ℝ} :
    let ν : ℝ → Measure (R → α) := fun y =>
      Measure.pi fun _ : R => Measure.count.tilted fun a => f₀ a + y * U a
    let m : ℝ → ℝ := fun y => ∫ a, U a ∂(Measure.count.tilted fun a => f₀ a + y * U a)
    let c : ℕ → ℝ → ℝ := fun j y =>
      ∫ a, (U a - m y) ^ j ∂(Measure.count.tilted fun a => f₀ a + y * U a)
    let V : ℝ → (R → α) → ℝ := fun y σ => ∑ r, U (σ r) - Fintype.card R * m y
    (∀ x ∈ Icc (-1 : ℝ) 1, ∫ σ, |Ψ₀ σ + x * Ψ₁ σ| * (|V x σ| ^ 3 +
        3 * Fintype.card R * c 2 x * |V x σ| + Fintype.card R * |c 3 x|) +
        3 * |Ψ₁ σ| * (V x σ ^ 2 + Fintype.card R * c 2 x) ∂(ν x) ≤ C) →
    |∫ u, ((u : ℤ) : ℝ) * ∫ σ, Ψ₀ σ + ((u : ℤ) : ℝ) * Ψ₁ σ ∂(ν ((u : ℤ) : ℝ))
        ∂(uniformOn (univ : Set ℤˣ)) -
      ∫ u, ∫ σ, (Ψ₀ σ + ((u : ℤ) : ℝ) * Ψ₁ σ) * V ((u : ℤ) : ℝ) σ + Ψ₁ σ
        ∂(ν ((u : ℤ) : ℝ)) ∂(uniformOn (univ : Set ℤˣ))| ≤ C / 3 := by
  intro ν m c V hC
  have hd := fun x => hasDerivAt_integral_pi_count_tilted_affine f₀ U Ψ₀ Ψ₁ x
  have hc2 : ∀ x, 0 ≤ c 2 x := fun x => integral_nonneg fun a => sq_nonneg _
  have h := norm_integral_units_smul_sub_integral_le (C := C)
    (fun x _ => (hd x).1.hasDerivWithinAt) (fun x _ => (hd x).2.1.hasDerivWithinAt)
    (fun x _ => (hd x).2.2.hasDerivWithinAt) ?_
  · simpa only [Real.norm_eq_abs, smul_eq_mul] using h
  intro x hx
  rw [Real.norm_eq_abs]
  refine (abs_integral_le_integral_abs).trans (le_trans (integral_mono Integrable.of_finite
    Integrable.of_finite fun σ => ?_) (hC x hx))
  have hR : (0 : ℝ) ≤ Fintype.card R := Nat.cast_nonneg _
  have h0 := hc2 x
  have e1 : |V x σ ^ 3 - 3 * Fintype.card R * c 2 x * V x σ - Fintype.card R * c 3 x| ≤
      |V x σ| ^ 3 + 3 * Fintype.card R * c 2 x * |V x σ| + Fintype.card R * |c 3 x| := by
    calc _ ≤ |V x σ ^ 3 - 3 * Fintype.card R * c 2 x * V x σ| + |Fintype.card R * c 3 x| :=
          abs_sub _ _
      _ ≤ |V x σ ^ 3| + |3 * Fintype.card R * c 2 x * V x σ| + |Fintype.card R * c 3 x| := by
          gcongr
          exact abs_sub _ _
      _ = _ := by
          rw [abs_pow, abs_mul, abs_mul (Fintype.card R : ℝ), abs_of_nonneg hR,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * Fintype.card R * c 2 x)]
  have e2 : |V x σ ^ 2 - Fintype.card R * c 2 x| ≤ V x σ ^ 2 + Fintype.card R * c 2 x :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (mul_nonneg hR h0)])
  calc _ ≤ |(Ψ₀ σ + x * Ψ₁ σ) * (V x σ ^ 3 - 3 * Fintype.card R * c 2 x * V x σ -
          Fintype.card R * c 3 x)| + |3 * Ψ₁ σ * (V x σ ^ 2 - Fintype.card R * c 2 x)| :=
        abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      gcongr

/-- **Gaussian integration by parts for an affine tilt.** With `Q(z) = ⟨Ψ₀ + z Ψ₁⟩_z` and
`Q'(z) = ⟨Ψ_z V_z + Ψ₁⟩_z` as in `hasDerivAt_integral_pi_count_tilted_affine`, for a standard
Gaussian `z`, `E z Q(z) = E Q'(z)`. -/
theorem integral_gaussianReal_mul_integral_pi_count_tilted_affine (f₀ U : α → ℝ)
    (Ψ₀ Ψ₁ : (R → α) → ℝ) :
    let ν : ℝ → Measure (R → α) := fun y =>
      Measure.pi fun _ : R => Measure.count.tilted fun a => f₀ a + y * U a
    let m : ℝ → ℝ := fun y => ∫ a, U a ∂(Measure.count.tilted fun a => f₀ a + y * U a)
    let V : ℝ → (R → α) → ℝ := fun y σ => ∑ r, U (σ r) - Fintype.card R * m y
    ∫ z, z * ∫ σ, Ψ₀ σ + z * Ψ₁ σ ∂(ν z) ∂(gaussianReal 0 1) =
      ∫ z, ∫ σ, (Ψ₀ σ + z * Ψ₁ σ) * V z σ + Ψ₁ σ ∂(ν z) ∂(gaussianReal 0 1) := by
  intro ν m V
  have hd := fun x => hasDerivAt_integral_pi_count_tilted_affine f₀ U Ψ₀ Ψ₁ x
  obtain ⟨C₀, hC₀⟩ := exists_abs_le_of_finite Ψ₀
  obtain ⟨C₁, hC₁⟩ := exists_abs_le_of_finite Ψ₁
  obtain ⟨M, hM⟩ := exists_abs_le_of_finite U
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (Classical.arbitrary α))
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ (Classical.arbitrary _))
  have hR : (0 : ℝ) ≤ Fintype.card R := Nat.cast_nonneg _
  have hΨ : ∀ z σ, |Ψ₀ σ + z * Ψ₁ σ| ≤ C₀ + |z| * C₁ := fun z σ =>
    (abs_add_le _ _).trans (add_le_add (hC₀ σ) (by rw [abs_mul]; gcongr; exact hC₁ σ))
  have avgα : ∀ (μ' : Measure α) [IsProbabilityMeasure μ'] (f : α → ℝ) (C : ℝ),
      (∀ x, |f x| ≤ C) → |∫ x, f x ∂μ'| ≤ C := fun μ' _ f C hf => by
    have := norm_integral_le_of_norm_le_const (μ := μ') (f := f) (C := C)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hf x)
    simpa [Real.norm_eq_abs] using this
  have avg : ∀ (μ' : Measure (R → α)) [IsProbabilityMeasure μ'] (f : (R → α) → ℝ) (C : ℝ),
      (∀ x, |f x| ≤ C) → |∫ x, f x ∂μ'| ≤ C := fun μ' _ f C hf => by
    have := norm_integral_le_of_norm_le_const (μ := μ') (f := f) (C := C)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hf x)
    simpa [Real.norm_eq_abs] using this
  have hm : ∀ z, |m z| ≤ M := fun z => avgα _ U M hM
  have hV : ∀ z σ, |V z σ| ≤ 2 * Fintype.card R * M := fun z σ => by
    refine (abs_sub _ _).trans ?_
    have h1 : |∑ r, U (σ r)| ≤ Fintype.card R * M := (Finset.abs_sum_le_sum_abs _ _).trans
      (by simpa using Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hM (σ r))
    rw [abs_mul, abs_of_nonneg hR]
    nlinarith [hm z]
  have hQb : ∀ z, |∫ σ, Ψ₀ σ + z * Ψ₁ σ ∂(ν z)| ≤ C₀ + |z| * C₁ := fun z =>
    avg _ _ _ (hΨ z)
  have hQ'b : ∀ z, |∫ σ, (Ψ₀ σ + z * Ψ₁ σ) * V z σ + Ψ₁ σ ∂(ν z)| ≤
      (C₀ + |z| * C₁) * (2 * Fintype.card R * M) + C₁ := fun z => by
    refine avg _ _ _ fun σ => (abs_add_le _ _).trans (add_le_add ?_ (hC₁ σ))
    rw [abs_mul]
    exact mul_le_mul (hΨ z σ) (hV z σ) (abs_nonneg _) ((abs_nonneg _).trans (hΨ z σ))
  have hz1 : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs
  have hz2 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hcont1 : Continuous fun z => ∫ σ, Ψ₀ σ + z * Ψ₁ σ ∂(ν z) :=
    continuous_iff_continuousAt.2 fun z => (hd z).1.differentiableAt.continuousAt
  have hcont2 : Continuous fun z => ∫ σ, (Ψ₀ σ + z * Ψ₁ σ) * V z σ + Ψ₁ σ ∂(ν z) :=
    continuous_iff_continuousAt.2 fun z => (hd z).2.1.differentiableAt.continuousAt
  have h := integral_id_mul_gaussianReal_eq 1 (fun z => (hd z).1)
    (((hz1.const_mul C₀).add (hz2.const_mul C₁)).mono'
      (continuous_id.mul hcont1).aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |z| * |∫ σ, Ψ₀ σ + z * Ψ₁ σ ∂(ν z)| ≤ |z| * (C₀ + |z| * C₁) :=
              mul_le_mul_of_nonneg_left (hQb z) (abs_nonneg z)
          _ = C₀ * |z| + C₁ * z ^ 2 := by rw [← sq_abs z]; ring))
    ((((integrable_const ((C₀ * (2 * Fintype.card R * M)) + C₁)).add
      (hz1.const_mul (C₁ * (2 * Fintype.card R * M))))).mono' hcont2.aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact (hQ'b z).trans_eq (by simp only [Pi.add_apply]; ring)))
  simpa using h


omit [Nonempty α] in
/-- **Continuity in an affine parameter.** If the energy `E y` and the observable `Ψ y` are affine
in `y`, the replica average `y ↦ ⟨Ψ y⟩_{E y}` is continuous. -/
theorem continuous_integral_pi_count_tilted_of_affine (E : ℝ → α → ℝ) (Ψ : ℝ → (R → α) → ℝ)
    (hE : ∀ y a, E y a = E 0 a + y * (E 1 a - E 0 a))
    (hΨ : ∀ y σ, Ψ y σ = Ψ 0 σ + y * (Ψ 1 σ - Ψ 0 σ)) :
    Continuous fun y => ∫ σ, Ψ y σ ∂(Measure.pi fun _ : R => Measure.count.tilted (E y)) :=
  continuous_integral_pi_count_tilted
    (fun a => (by fun_prop : Continuous fun y => E 0 a + y * (E 1 a - E 0 a)).congr
      fun y => (hE y a).symm)
    (fun σ => (by fun_prop : Continuous fun y => Ψ 0 σ + y * (Ψ 1 σ - Ψ 0 σ)).congr
      fun y => (hΨ y σ).symm)

/-- **Gaussian integrability in an affine parameter.** If the energy `E y` and the observable
`Ψ y` are affine in `y`, the replica average `y ↦ ⟨Ψ y⟩_{E y}` is continuous with linear growth,
hence integrable against the standard Gaussian. -/
theorem integrable_integral_pi_count_tilted_of_affine (E : ℝ → α → ℝ) (Ψ : ℝ → (R → α) → ℝ)
    (hE : ∀ y a, E y a = E 0 a + y * (E 1 a - E 0 a))
    (hΨ : ∀ y σ, Ψ y σ = Ψ 0 σ + y * (Ψ 1 σ - Ψ 0 σ)) :
    Integrable (fun y => ∫ σ, Ψ y σ ∂(Measure.pi fun _ : R => Measure.count.tilted (E y)))
      (gaussianReal 0 1) := by
  obtain ⟨C₀, hC₀⟩ := exists_abs_le_of_finite (Ψ 0)
  obtain ⟨C₁, hC₁⟩ := exists_abs_le_of_finite fun σ => Ψ 1 σ - Ψ 0 σ
  have hz1 : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs
  refine ((integrable_const C₀).add (hz1.mul_const C₁)).mono'
    (continuous_integral_pi_count_tilted_of_affine E Ψ hE hΨ).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have hb : ∀ σ, ‖Ψ y σ‖ ≤ C₀ + |y| * C₁ := fun σ => by
    rw [Real.norm_eq_abs, hΨ y σ]
    exact (abs_add_le _ _).trans (add_le_add (hC₀ σ) (by rw [abs_mul]; gcongr; exact hC₁ σ))
  have := norm_integral_le_of_norm_le_const
    (μ := Measure.pi fun _ : R => Measure.count.tilted (E y)) (ae_of_all _ hb)
  simpa using this

/-- The same with the factor `y`: `y ↦ y ⟨Ψ y⟩_{E y}` is integrable against the standard
Gaussian (quadratic growth). -/
theorem integrable_mul_integral_pi_count_tilted_of_affine (E : ℝ → α → ℝ) (Ψ : ℝ → (R → α) → ℝ)
    (hE : ∀ y a, E y a = E 0 a + y * (E 1 a - E 0 a))
    (hΨ : ∀ y σ, Ψ y σ = Ψ 0 σ + y * (Ψ 1 σ - Ψ 0 σ)) :
    Integrable (fun y => y * ∫ σ, Ψ y σ ∂(Measure.pi fun _ : R => Measure.count.tilted (E y)))
      (gaussianReal 0 1) := by
  obtain ⟨C₀, hC₀⟩ := exists_abs_le_of_finite (Ψ 0)
  obtain ⟨C₁, hC₁⟩ := exists_abs_le_of_finite fun σ => Ψ 1 σ - Ψ 0 σ
  have hz1 : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs
  have hz2 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  refine ((hz1.mul_const C₀).add (hz2.mul_const C₁)).mono'
    (continuous_id.mul
      (continuous_integral_pi_count_tilted_of_affine E Ψ hE hΨ)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have hb : ∀ σ, ‖Ψ y σ‖ ≤ C₀ + |y| * C₁ := fun σ => by
    rw [Real.norm_eq_abs, hΨ y σ]
    exact (abs_add_le _ _).trans (add_le_add (hC₀ σ) (by rw [abs_mul]; gcongr; exact hC₁ σ))
  have h : ‖∫ σ, Ψ y σ ∂(Measure.pi fun _ : R => Measure.count.tilted (E y))‖ ≤ C₀ + |y| * C₁ := by
    simpa using norm_integral_le_of_norm_le_const
      (μ := Measure.pi fun _ : R => Measure.count.tilted (E y)) (ae_of_all _ hb)
  rw [norm_mul, Real.norm_eq_abs]
  calc |y| * ‖∫ σ, Ψ y σ ∂(Measure.pi fun _ : R => Measure.count.tilted (E y))‖
      ≤ |y| * (C₀ + |y| * C₁) := mul_le_mul_of_nonneg_left h (abs_nonneg y)
    _ = |y| * C₀ + y ^ 2 * C₁ := by rw [← sq_abs y]; ring

/-! ### Replica covariances along a tilt direction -/

section ReplicaCovariance

omit [Nonempty α]

/-- On a finite space, the replica difference is the covariance with the centred sum:
`replicaDiff ν G h = ⟨G (∑_r h(σ_r) - |R| ∫ h dν)⟩`. -/
theorem replicaDiff_eq_integral_sub_card_mul (ν : Measure α) [IsProbabilityMeasure ν]
    (G : (R → α) → ℝ) (h : α → ℝ) :
    replicaDiff ν G h = ∫ σ, G σ * (∑ r, h (σ r) - Fintype.card R * ∫ a, h a ∂ν)
      ∂(Measure.pi fun _ : R => ν) := by
  rw [← integral_pi_cov_sum_eq_sum_sub_fresh_of_integrable ν G
    (measurable_of_finite G).aestronglyMeasurable h Integrable.of_finite
    (fun _ => Integrable.of_finite), integral_pi_sum_eval ν h Integrable.of_finite]
  simp_rw [mul_sub]
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_mul_const]

/-- An observable of the first `|R|` replicas, covaried with the centred sum over `|R| + 1`
replicas, gives the replica difference over `|R|` replicas: the fresh replica integrates out. -/
theorem integral_pi_option_comp_some_mul_eq_replicaDiff (ν : Measure α) [IsProbabilityMeasure ν]
    (F : (R → α) → ℝ) (X : α → ℝ) :
    ∫ τ : Option R → α, F (fun r => τ (some r)) *
        (∑ o, X (τ o) - (Fintype.card R + 1) * ∫ a, X a ∂ν)
        ∂(Measure.pi fun _ : Option R => ν) = replicaDiff ν F X := by
  have hfresh := integral_pi_fresh_replica_mul ν (e := some) (Option.some_injective R)
    (r := none) (fun i => Option.some_ne_none i) F X (measurable_of_finite F).aestronglyMeasurable
    (measurable_of_finite X).aestronglyMeasurable
  have hsome : ∀ G : (R → α) → ℝ, ∫ τ : Option R → α, G (fun r => τ (some r))
      ∂(Measure.pi fun _ : Option R => ν) = ∫ σ, G σ ∂(Measure.pi fun _ : R => ν) := fun G =>
    integral_pi_comp_injective ν (Option.some_injective R) G
      (measurable_of_finite G).aestronglyMeasurable
  rw [replicaDiff_eq_integral_sub_card_mul]
  simp only [Fintype.sum_option, mul_sub, mul_add, Finset.mul_sum]
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, hfresh,
    integral_finsetSum _ fun _ _ => Integrable.of_finite, integral_mul_const,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_mul_const,
    integral_finsetSum _ fun _ _ => Integrable.of_finite]
  rw [Finset.sum_congr rfl fun i _ => hsome (fun σ => F σ * X (σ i)), hsome F]
  ring

/-- **Double replica difference on a finite space.** The covariance of `Ψ W`, with
`W = ∑_r X(σ_r) - |R| X(σ_*)`, against the centred sum `∑_o c X(σ_o) - (|R| + 1) ⟨c X⟩` over
`|R| + 1` replicas is `2 c` times the pair average of `X ⊗ X` plus `c` times the replica
difference of `X²` (`replicaDiffWith_replicaDiff_eq` in covariance form). -/
theorem integral_pi_option_mul_replicaDiff_eq [LinearOrder R] (ν : Measure α)
    [IsProbabilityMeasure ν] (Ψ : (R → α) → ℝ) (X : α → ℝ) (c : ℝ) :
    ∫ τ : Option R → α, Ψ (fun r => τ (some r)) *
        (∑ r, X (τ (some r)) - Fintype.card R * X (τ none)) *
        (∑ o, c * X (τ o) - (Fintype.card R + 1) * ∫ a, c * X a ∂ν)
        ∂(Measure.pi fun _ : Option R => ν) =
      2 * c * replicaPairAverage ν Ψ (fun a b => X a * X b) +
        c * replicaDiff ν Ψ (fun a => X a * X a) := by
  obtain ⟨M, hM⟩ := exists_abs_le_of_finite Ψ
  obtain ⟨B, hB⟩ := exists_abs_le_of_finite X
  rw [← replicaDiffWith_replicaDiff_eq ν Ψ (measurable_of_finite Ψ) hM X (measurable_of_finite X)
    hB c, replicaDiffWith]
  simp only [replicaDiff_eq_integral_sub_card_mul, Fintype.card_option, Nat.cast_add,
    Nat.cast_one]
  rw [← integral_finsetSum _ fun _ _ => Integrable.of_finite,
    ← integral_const_mul (Fintype.card R : ℝ),
    ← integral_sub Integrable.of_finite Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  beta_reduce
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp only [← Finset.mul_sum]
  ring

/-- **The integration-by-parts main term in one direction.** For the observable
`β Ψ W + F` of `|R| + 1` replicas, with `W = ∑_r X(σ_r) - |R| X(σ_*)` and `F` a function of the
first `|R|` replicas, the derivative along the tilt direction `X` (the covariance with
`∑_o X(σ_o) - (|R| + 1) ⟨X⟩`) plus the extra term `F W` (from an observable that moves with the
direction) is `β (2 ⟨Ψ; X ⊗ X⟩_pair + D[Ψ; X²]) + 2 D[F; X]`. -/
theorem integral_pi_option_replicaDiff_affine_eq [LinearOrder R] (ν : Measure α)
    [IsProbabilityMeasure ν] (Ψ F : (R → α) → ℝ) (X : α → ℝ) (β : ℝ) :
    ∫ τ : Option R → α,
        (β * Ψ (fun r => τ (some r)) * (∑ r, X (τ (some r)) - Fintype.card R * X (τ none)) +
            F (fun r => τ (some r))) *
          (∑ o, X (τ o) - (Fintype.card R + 1) * ∫ a, X a ∂ν) +
        F (fun r => τ (some r)) * (∑ r, X (τ (some r)) - Fintype.card R * X (τ none))
        ∂(Measure.pi fun _ : Option R => ν) =
      β * (2 * replicaPairAverage ν Ψ (fun a b => X a * X b) +
        replicaDiff ν Ψ (fun a => X a * X a)) + 2 * replicaDiff ν F X := by
  have h1 := integral_pi_option_mul_replicaDiff_eq ν Ψ X 1
  have h2 := integral_pi_option_comp_some_mul_eq_replicaDiff ν F X
  have h3 : replicaDiff ν F X = ∫ τ : Option R → α, F (fun r => τ (some r)) *
      (∑ r, X (τ (some r)) - Fintype.card R * X (τ none))
      ∂(Measure.pi fun _ : Option R => ν) :=
    replicaDiff_eq_integral_of_integrable ν F X fun _ => Integrable.of_finite
  simp only [mul_one, one_mul] at h1
  rw [two_mul (replicaDiff ν F X), ← h1]
  nth_rewrite 1 [← h2]
  rw [h3, ← integral_const_mul β, ← integral_add Integrable.of_finite Integrable.of_finite,
    ← integral_add Integrable.of_finite Integrable.of_finite]
  exact integral_congr_ae (ae_of_all _ fun τ => by ring)

end ReplicaCovariance

end SpinGlasses
