/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Gaussian.GibbsSplitting
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The increment of the free energy when one coordinate is added

Let the energy of a system with `n` coordinates be a centered Gaussian field with the covariance
`n ξ(R)`, where `R` is the overlap. The Aizenman–Sims–Starr scheme writes the increment
`𝔼 log Z_{n+1} - 𝔼 log Z_n` as the difference of two averages with the Gibbs measure of one field
with the covariance `(n + 1) ξ(n R / (n + 1))`. The two averages are over Gaussian processes with the
covariances `ξ'(R)` and `θ(R) = R ξ'(R) - ξ(R)`.

The proof compares covariances, and not the coordinates of the disorder. So the statement holds for
every finite set of configurations with an overlap in `[-1, 1]`, every finite set of values of the
new coordinate in `[-1, 1]` and every `ξ` with a uniformly continuous derivative on `[-1, 1]`. The
error is explicit. The covariances may contain an additional term that changes slowly, which is
needed for the perturbation that gives the Ghirlanda–Guerra identities.

## Main declarations

* `SpinGlasses.abs_mul_overlap_increment_sub_le`: the expansion of `(n + 1) ξ` at the new overlap.
* `SpinGlasses.abs_integral_log_sum_exp_increment_sub_le`: the increment of the free energy.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.5, Theorem 3.6.
* [M. Aizenman, R. Sims, S. Starr, *An extended variational principle for the SK spin-glass model*,
  Phys. Rev. B 68, 2003].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

/-- Adding one coordinate with product `w ∈ [-1, 1]` to `n` coordinates with overlap `x ∈ [-1, 1]`
gives an overlap in `[-1, 1]` at a distance at most `2 / (n + 1)` from `x`. -/
theorem mul_add_div_add_one_mem_Icc_and_abs_sub_le {n x w : ℝ} (hn : 0 ≤ n)
    (hx : x ∈ Icc (-1 : ℝ) 1) (hw : w ∈ Icc (-1 : ℝ) 1) :
    (n * x + w) / (n + 1) ∈ Icc (-1 : ℝ) 1 ∧ |(n * x + w) / (n + 1) - x| ≤ 2 / (n + 1) := by
  have hn1 : 0 < n + 1 := by linarith
  refine ⟨⟨(le_div_iff₀ hn1).2 (by nlinarith [hx.1, hw.1]),
    (div_le_iff₀ hn1).2 (by nlinarith [hx.2, hw.2])⟩, ?_⟩
  rw [show (n * x + w) / (n + 1) - x = (w - x) / (n + 1) by field_simp; ring, abs_div,
    abs_of_pos hn1]
  exact div_le_div_of_nonneg_right
    (abs_le.2 ⟨by linarith [hx.2, hw.1], by linarith [hx.1, hw.2]⟩) hn1.le

/-- **The increment of `ξ` when one coordinate is added to the overlap.** Let `x ∈ [-1, 1]` be the
overlap of `n` coordinates, and let `w ∈ [-1, 1]` be the product of the new coordinates. The overlap
of `n + 1` coordinates is `(n x + w) / (n + 1)`. If `ξ'` changes by at most `δ` on the distance
`2 / (n + 1)` from `x`, then `(n + 1) ξ((n x + w) / (n + 1))` is `(n + 1) ξ(n x / (n + 1)) + w ξ'(x)`
up to `δ`. -/
theorem abs_mul_overlap_increment_sub_le {ξ ξ' : ℝ → ℝ} {n δ x w : ℝ} (hn : 0 ≤ n)
    (hξ : ∀ y ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ξ (ξ' y) (Icc (-1) 1) y)
    (hx : x ∈ Icc (-1 : ℝ) 1) (hw : w ∈ Icc (-1 : ℝ) 1)
    (hδ : ∀ y ∈ Icc (-1 : ℝ) 1, |y - x| ≤ 2 / (n + 1) → |ξ' y - ξ' x| ≤ δ) :
    |(n + 1) * ξ ((n * x + w) / (n + 1)) - (n + 1) * ξ (n * x / (n + 1)) - w * ξ' x| ≤ δ := by
  have hn1 : 0 < n + 1 := by linarith
  let s : Set ℝ := Icc (-1) 1 ∩ Metric.closedBall x (2 / (n + 1))
  have hs : Convex ℝ s := (convex_Icc _ _).inter (convex_closedBall _ _)
  have hmem : ∀ v ∈ Icc (-1 : ℝ) 1, (n * x + v) / (n + 1) ∈ s :=
    fun v hv => mul_add_div_add_one_mem_Icc_and_abs_sub_le hn hx hv
  have h0 := hmem 0 ⟨by norm_num, by norm_num⟩
  rw [add_zero] at h0
  have key := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := ξ) (f' := fun y => ContinuousLinearMap.toSpanSingleton ℝ (ξ' y))
    (φ := ContinuousLinearMap.toSpanSingleton ℝ (ξ' x)) (C := δ)
    (fun y (hy : y ∈ s) => ((hξ y hy.1).mono inter_subset_left).hasFDerivWithinAt)
    (fun y (hy : y ∈ s) => by
      rw [show ContinuousLinearMap.toSpanSingleton ℝ (ξ' y) - .toSpanSingleton ℝ (ξ' x) =
        .toSpanSingleton ℝ (ξ' y - ξ' x) by ext; simp, ContinuousLinearMap.norm_toSpanSingleton]
      exact hδ y hy.1 (by simpa [Real.dist_eq] using hy.2)) h0 (hmem w hw)
  have e : (n * x + w) / (n + 1) - n * x / (n + 1) = w / (n + 1) := by ring
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ x hx (by simpa using by positivity))
  rw [e, ContinuousLinearMap.toSpanSingleton_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos hn1, smul_eq_mul] at key
  calc _ = |(n + 1) * (ξ ((n * x + w) / (n + 1)) - ξ (n * x / (n + 1)) -
          w / (n + 1) * ξ' x)| := congrArg abs (by field_simp)
    _ = (n + 1) * |ξ ((n * x + w) / (n + 1)) - ξ (n * x / (n + 1)) - w / (n + 1) * ξ' x| := by
        rw [abs_mul, abs_of_pos hn1]
    _ ≤ (n + 1) * (δ * (|w| / (n + 1))) := mul_le_mul_of_nonneg_left key hn1.le
    _ = δ * |w| := by field_simp
    _ ≤ δ := mul_le_of_le_one_right hδ0 (abs_le.2 hw)

/-- **One step of the Aizenman–Sims–Starr scheme.** Let `S` be a finite set of configurations with
an overlap `R` in `[-1, 1]`, and let `E` be a finite set of values of one more coordinate, with
`|u e| ≤ 1`. The configurations `c = φ (s, e)` of the larger system have the overlap
`(n R + u u') / (n + 1)`. Let `X₁` and `X₀` be centered Gaussian energies of the two systems with
covariances `(n + 1) ξ + g₁` and `n ξ + g₀` at the overlaps, and let `X'` have the covariance
`(n + 1) ξ(n R / (n + 1)) + g₀(R)`. Let `z` and `y` be centered Gaussian processes on `S` with
covariances `ξ'(R)` and `R ξ'(R) - ξ(R)`. If `ξ'` changes by at most `δ` on distances `2 / (n + 1)`,
and `g₁`, `g₀` differ by at most `η` at points with this distance, then the increment of the free
energy is
`𝔼 log ∫ ∑ e, exp (u e * z s) dG(s) - 𝔼 log ∫ exp (y s) dG(s)` up to `2 δ + η`, where `G` is the
Gibbs measure of `X'`. -/
theorem abs_integral_log_sum_exp_increment_sub_le {S E C Ω₁ Ω₀ Ω' Ωz Ωy : Type*} [Fintype S]
    [Nonempty S] [Fintype E] [Nonempty E] [Fintype C] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω₁] [MeasurableSpace Ω₀] [MeasurableSpace Ω']
    [MeasurableSpace Ωz] [MeasurableSpace Ωy] {P₁ : Measure Ω₁} {P₀ : Measure Ω₀} {P' : Measure Ω'}
    {Pz : Measure Ωz} {Py : Measure Ωy} (φ : S × E ≃ C) {R : S → S → ℝ} {u : E → ℝ}
    (hR : ∀ s t, R s t ∈ Icc (-1 : ℝ) 1) (hu : ∀ e, |u e| ≤ 1) {ξ ξ' g₀ g₁ : ℝ → ℝ} {n δ η : ℝ}
    (hn : 0 ≤ n) (hξ : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ξ (ξ' x) (Icc (-1) 1) x)
    (hδ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, |x - y| ≤ 2 / (n + 1) → |ξ' x - ξ' y| ≤ δ)
    (hη : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, |x - y| ≤ 2 / (n + 1) → |g₁ x - g₀ y| ≤ η)
    {X₁ : C → Ω₁ → ℝ} {X₀ : S → Ω₀ → ℝ} {X' : S → Ω' → ℝ} {z : S → Ωz → ℝ} {y : S → Ωy → ℝ}
    (hX₁ : HasGaussianLaw (fun ω c => X₁ c ω) P₁) (hX₀ : HasGaussianLaw (fun ω s => X₀ s ω) P₀)
    (hX' : HasGaussianLaw (fun ω s => X' s ω) P') (hz : HasGaussianLaw (fun ω s => z s ω) Pz)
    (hy : HasGaussianLaw (fun ω s => y s ω) Py) (h₁ : ∀ c, ∫ ω, X₁ c ω ∂P₁ = 0)
    (h₀ : ∀ s, ∫ ω, X₀ s ω ∂P₀ = 0) (h' : ∀ s, ∫ ω, X' s ω ∂P' = 0)
    (hz0 : ∀ s, ∫ ω, z s ω ∂Pz = 0) (hy0 : ∀ s, ∫ ω, y s ω ∂Py = 0)
    (hc₁ : ∀ a b, ∫ ω, X₁ (φ a) ω * X₁ (φ b) ω ∂P₁ =
      (n + 1) * ξ ((n * R a.1 b.1 + u a.2 * u b.2) / (n + 1)) +
        g₁ ((n * R a.1 b.1 + u a.2 * u b.2) / (n + 1)))
    (hc₀ : ∀ s t, ∫ ω, X₀ s ω * X₀ t ω ∂P₀ = n * ξ (R s t) + g₀ (R s t))
    (hc' : ∀ s t, ∫ ω, X' s ω * X' t ω ∂P' = (n + 1) * ξ (n * R s t / (n + 1)) + g₀ (R s t))
    (hcz : ∀ s t, ∫ ω, z s ω * z t ω ∂Pz = ξ' (R s t))
    (hcy : ∀ s t, ∫ ω, y s ω * y t ω ∂Py = R s t * ξ' (R s t) - ξ (R s t)) :
    |∫ ω, Real.log (∑ c, Real.exp (X₁ c ω)) ∂P₁ - ∫ ω, Real.log (∑ s, Real.exp (X₀ s ω)) ∂P₀ -
      ∫ ω', ((∫ ω, Real.log (∫ s, ∑ e, Real.exp (u e * z s ω)
          ∂(Measure.count.tilted fun s => X' s ω')) ∂Pz) -
        ∫ ω, Real.log (∫ s, Real.exp (y s ω) ∂(Measure.count.tilted fun s => X' s ω')) ∂Py) ∂P'| ≤
      2 * δ + η := by
  have hn1 : 0 < n + 1 := by linarith
  have := hX'.isProbabilityMeasure
  have := hz.isProbabilityMeasure
  have := hy.isProbabilityMeasure
  have huu : ∀ e e', u e * u e' ∈ Icc (-1 : ℝ) 1 := fun e e' => abs_le.1 <| by
    rw [abs_mul]
    exact (mul_le_mul (hu e) (hu e') (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  let Lz : (S → ℝ) →L[ℝ] (S × E → ℝ) := ContinuousLinearMap.pi fun x =>
    u x.2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) x.1
  let Ly : (S → ℝ) →L[ℝ] (S × Unit → ℝ) := ContinuousLinearMap.pi fun x =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) x.1
  have k₁ := abs_integral_log_sum_exp_sub_gibbs_le_of_covariance φ
    (V := fun x ω => u x.2 * z x.1 ω) (δ := δ + η) hX₁ hX' (hz.map Lz) h₁ h'
    (fun x => by rw [integral_const_mul, hz0, mul_zero]) fun a b => by
      have hx := hR a.1 b.1
      have hw := huu a.2 b.2
      have e1 := abs_mul_overlap_increment_sub_le hn hξ hx hw fun y hy h => hδ y hy _ hx h
      have e2 := hη _ (mul_add_div_add_one_mem_Icc_and_abs_sub_le hn hx hw).1 _ hx
        (mul_add_div_add_one_mem_Icc_and_abs_sub_le hn hx hw).2
      simp_rw [mul_mul_mul_comm (u _)]
      rw [hc₁, hc', integral_const_mul, hcz]
      refine (le_of_eq (congrArg abs ?_)).trans ((abs_add_le _ _).trans (add_le_add e1 e2))
      ring
  have k₀ := abs_integral_log_sum_exp_sub_gibbs_le_of_covariance (Equiv.prodPUnit S)
    (V := fun x ω => y x.1 ω) (δ := δ) hX₀ hX' (hy.map Ly) h₀ h' (fun x => hy0 _) fun a b => by
      have hx := hR a.1 b.1
      have e1 := abs_mul_overlap_increment_sub_le hn hξ hx hx fun y hy h => hδ y hy _ hx h
      rw [show n * R a.1 b.1 + R a.1 b.1 = R a.1 b.1 * (n + 1) by ring,
        mul_div_cancel_right₀ _ hn1.ne'] at e1
      rw [Equiv.prodPUnit_apply, Equiv.prodPUnit_apply, hc₀, hc', hcy]
      refine (le_of_eq (congrArg abs ?_)).trans e1
      ring
  have i₁ := (integral_log_sum_exp_add_prod_eq (V := fun (x : S × E) ω => u x.2 * z x.1 ω)
    (fun s => (hX'.eval s).memLp_two.integrable one_le_two)
    fun x => ((hz.eval x.1).memLp_two.integrable one_le_two).const_mul _).1
  have i₀ := (integral_log_sum_exp_add_prod_eq (V := fun (x : S × Unit) ω => y x.1 ω)
    (fun s => (hX'.eval s).memLp_two.integrable one_le_two)
    fun x => (hy.eval x.1).memLp_two.integrable one_le_two).1
  simp only [Finset.univ_unique, Finset.sum_singleton] at k₀ i₀
  rw [integral_sub i₁ i₀]
  rw [abs_le] at k₀ k₁ ⊢
  constructor <;> linarith [k₀.1, k₀.2, k₁.1, k₁.2]

end SpinGlasses
