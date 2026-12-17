/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Gaussian.GaussianIBPRandomBias
public import LeanMachineLearning.SpinGlasses.Gibbs.ObservableConcentration

/-!
# A Gaussian perturbation of the Hamiltonian forces the Ghirlanda–Guerra identities

Let `X` be a random function on a finite set, and let `g` be a centered Gaussian field that is
independent of `X`, with covariance `C` and `C a a = 1`. Consider the Gibbs measure of the energy
`X + x s g`, where `s` is large and `x ∈ [1, 2]`. If the free energy `φ x` is concentrated on a
scale `v` that is much smaller than `s²`, then, for most `x`,

* `g` is close to the constant `𝔼⟨g⟩` under the Gibbs measure (Panchenko, Theorem 3.3), and
* the overlap `C` satisfies the Ghirlanda–Guerra identities approximately (Panchenko, Eq. (3.37)).

In the book the finite set is `{-1, 1}^N`, `C` is the power `R^p` of the overlap, and `s` stands for
`2^{-p} s`. None of this is needed. The constant `48` of the book is replaced by `27`.

## Main declarations

* `ProbabilityTheory.intervalIntegral_integral_abs_sub_gaussian_le`: Theorem 3.3.
* `ProbabilityTheory.abs_gibbs_replica_defect_le`: the defect in the identities is bounded by the
  fluctuations of the field.
* `ProbabilityTheory.intervalIntegral_abs_gibbs_replica_defect_le`: Eq. (3.37).

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.2.
-/

@[expose] public section

open MeasureTheory Finset

namespace ProbabilityTheory

variable {α R Ω₀ Ω : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] [Fintype R] [MeasurableSpace Ω₀] [MeasurableSpace Ω]
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P : Measure Ω} {X : Ω₀ → α → ℝ} {g : α → Ω → ℝ}
  {C : α → α → ℝ} {s v : ℝ}

omit [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The covariance of a Gaussian field with variance one has absolute value at most one. -/
theorem abs_covariance_le_one_of_hasGaussianLaw
    (hg : HasGaussianLaw (fun ω a => g a ω) P)
    (hC : ∀ a b, C a b = ∫ ω, g a ω * g b ω ∂P) (hC1 : ∀ a, C a a = 1) (a b : α) :
    |C a b| ≤ 1 := by
  have := Fintype.ofFinite α
  have h1 : ∀ a, ∫ ω, g a ω ^ 2 ∂P ≤ 1 ^ 2 := fun a => by
    rw [one_pow, ← hC1 a, hC]
    exact (integral_congr_ae (ae_of_all _ fun ω => sq _)).le
  simpa [hC] using abs_integral_mul_le_of_integral_sq_le (hg.eval a).memLp_two
    (hg.eval b).memLp_two zero_le_one zero_le_one (h1 a) (h1 b)

/-- The mean of the perturbing field under the Gibbs measure (Panchenko, Eq. (3.32)):
`𝔼⟨g⟩ = x s (1 - 𝔼⟨C(σ¹, σ²)⟩)`. -/
theorem integral_gibbs_average_gaussian_perturbation (hX : ∀ a, AEMeasurable (fun ω => X ω a) P₀)
    (hg : HasGaussianLaw (fun ω a => g a ω) P) (hg0 : ∀ a, ∫ ω, g a ω ∂P = 0)
    (hC : ∀ a b, C a b = ∫ ω, g a ω * g b ω ∂P) (hC1 : ∀ a, C a a = 1) (s x : ℝ) :
    ∫ ω, ∫ a, g a ω.2 ∂(Measure.count.tilted fun a => X ω.1 a + x * (s * g a ω.2)) ∂(P₀.prod P) =
      x * s * (1 - ∫ ω, ∫ τ, C (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 =>
        Measure.count.tilted fun a => X ω.1 a + x * (s * g a ω.2)) ∂(P₀.prod P)) := by
  have hP := hg.isProbabilityMeasure
  have hE : ∀ a, AEMeasurable (fun ω : Ω₀ × Ω => X ω.1 a + x * (s * g a ω.2)) (P₀.prod P) :=
    fun a => (hX a).comp_fst.add ((((hg.aemeasurable.eval a).comp_snd).const_mul s).const_mul x)
  have h := integral_prod_gibbs_average_gaussian hX hg hg0 hC (x * s)
  simp only [mul_assoc x s, hC1] at h
  rw [h, mul_assoc]
  congr 2
  have e : ∀ ω : Ω₀ × Ω, ∫ τ, (1 - C (τ 0) (τ 1)) ∂(Measure.pi fun _ : Fin 2 =>
        Measure.count.tilted fun a => X ω.1 a + x * (s * g a ω.2)) =
      1 - ∫ τ, C (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 =>
        Measure.count.tilted fun a => X ω.1 a + x * (s * g a ω.2)) := fun ω => by
    have : IsProbabilityMeasure (Measure.count.tilted fun a => X ω.1 a + x * (s * g a ω.2)) :=
      isProbabilityMeasure_tilted .of_finite
    rw [integral_sub (integrable_const _) .of_finite]
    simp
  simp only [e]
  rw [integral_sub (integrable_const _) (integrable_integral_pi_count_tilted_det hE _)]
  simp

/-- **A Gaussian perturbation is concentrated under the Gibbs measure** (Panchenko, Theorem 3.3).
Let `φ x` be the free energy of `X + x s g`. If `𝔼|φ x - 𝔼 φ x| ≤ v` for `x ∈ [0, 3]`, and
`v ≤ s²`, then `∫₁² 𝔼⟨|g - 𝔼⟨g⟩|⟩ dx ≤ 2 + 27 √v`. The integrand is an integrable function of
`x`. -/
theorem intervalIntegral_integral_abs_sub_gaussian_le [Fintype α]
    (hX : ∀ a, AEMeasurable (fun ω => X ω a) P₀)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (X ω a))) P₀)
    (hg : HasGaussianLaw (fun ω a => g a ω) P) (hg0 : ∀ a, ∫ ω, g a ω ∂P = 0)
    (hC : ∀ a b, C a b = ∫ ω, g a ω * g b ω ∂P) (hC1 : ∀ a, C a a = 1) (hs : 0 < s)
    (hv0 : 0 < v) (hvs : v ≤ s ^ 2) {φ : ℝ → Ω₀ × Ω → ℝ}
    (hφ : ∀ x ω, φ x ω = Real.log (∑ a, Real.exp (X ω.1 a + x * (s * g a ω.2))))
    (hv : ∀ x ∈ Set.Icc 0 3, ∫ ω, |φ x ω - ∫ ω', φ x ω' ∂(P₀.prod P)| ∂(P₀.prod P) ≤ v)
    {m : ℝ → ℝ} (hm : ∀ x, m x = ∫ ω, ∫ a, g a ω.2
      ∂(Measure.count.tilted fun a => X ω.1 a + x * (s * g a ω.2)) ∂(P₀.prod P)) :
    IntervalIntegrable (fun x => ∫ ω, ∫ a, |g a ω.2 - m x|
      ∂(Measure.count.tilted fun a => X ω.1 a + x * (s * g a ω.2)) ∂(P₀.prod P)) volume 1 2 ∧
    ∫ x in (1 : ℝ)..2, ∫ ω, ∫ a, |g a ω.2 - m x|
      ∂(Measure.count.tilted fun a => X ω.1 a + x * (s * g a ω.2)) ∂(P₀.prod P) ≤
        2 + 27 * √v := by
  have hP := hg.isProbabilityMeasure
  have hCle := abs_covariance_le_one_of_hasGaussianLaw hg hC hC1
  set q : ℝ → ℝ := fun x => ∫ ω, ∫ τ, C (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 =>
    Measure.count.tilted fun a => X ω.1 a + x * (s * g a ω.2)) ∂(P₀.prod P) with hqdef
  have hq : ∀ x, -1 ≤ q x ∧ q x ≤ 1 := fun x => by
    have := norm_integral_le_of_norm_le_const (μ := P₀.prod P) (C := 1)
      (f := fun ω => ∫ τ, C (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 =>
        Measure.count.tilted fun a => X ω.1 a + x * (s * g a ω.2)))
      (ae_of_all _ fun ω => abs_integral_pi_count_tilted_le _ fun τ => hCle _ _)
    exact abs_le.1 (by simpa using this)
  have hmq : ∀ x, s * m x = x * s ^ 2 * (1 - q x) := fun x => by
    rw [hm, integral_gibbs_average_gaussian_perturbation hX hg hg0 hC hC1]
    ring
  have hv' := Real.sqrt_pos.2 hv0
  have hy1 : √v / s ≤ 1 := (div_le_one hs).2 ((Real.sqrt_le_left hs.le).2 hvs)
  -- the general theorem for the observable `s g`
  obtain ⟨hKi, hK⟩ := intervalIntegral_integral_abs_sub_count_tilted_le (P := P₀.prod P)
    (X := fun ω => X ω.1) (b := fun ω a => s * g a ω.2) (fun a => (hX a).comp_fst)
    (fun a => ((hg.eval a).integrable.comp_snd P₀).const_mul s) (hZ.comp_fst P) hφ
    (m := fun x => s * m x) (fun x => by simp only [hm, integral_const_mul])
    (t₁ := 1) (t₂ := 2) (y := √v / s) (v := v) (M := 6 * s ^ 2) one_le_two (by positivity)
    (fun t ht => hv t ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun t ht => by
      have h0 : 0 ≤ t := by linarith [ht.1]
      have h3 : t ≤ 3 := by linarith [ht.2]
      rw [hmq, abs_of_nonneg (mul_nonneg (by positivity) (by linarith [(hq t).2]))]
      calc t * s ^ 2 * (1 - q t) ≤ 3 * s ^ 2 * 2 := by
            gcongr
            · linarith [(hq t).2]
            · linarith [(hq t).1]
        _ = _ := by ring
  have hscale : ∀ x ω a, |s * g a ω - s * m x| = s * |g a ω - m x| := fun x ω a => by
    rw [← mul_sub, abs_mul, abs_of_pos hs]
  simp only [hscale, integral_const_mul, intervalIntegral.integral_const_mul] at hKi hK
  refine ⟨by simpa [hs.ne'] using hKi.const_mul s⁻¹, le_of_mul_le_mul_left (hK.trans ?_) hs⟩
  have h1 : √((2 - 1) * (s * m 2 - s * m 1)) ≤ 2 * s := by
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    rw [hmq, hmq]
    nlinarith [mul_le_mul_of_nonneg_left (hq 2).1 (sq_nonneg s),
      mul_le_mul_of_nonneg_left (hq 1).2 (sq_nonneg s)]
  have h2 : 4 * (√v / s) * (6 * s ^ 2) + (2 - 1) * (3 * v / (√v / s)) = 27 * √v * s := by
    field_simp
    rw [Real.sq_sqrt hv0.le]
    ring
  rw [h2]
  linarith

/-- **The defect in the Ghirlanda–Guerra identities is bounded by the fluctuations of the field**
(Panchenko, Eq. (3.36)).  Let `⟨·⟩` be the Gibbs average for the energy `X + x s g`, and let
`|Φ| ≤ 1` be a function of `n = |R|` replicas. With `C(σ, σ) = 1`,
`x s |𝔼⟨Φ (∑_{r ≠ r₀} C(σ^{r₀}, σʳ) - n C(σ^{r₀}, σ^{n+1}))⟩ + 𝔼⟨Φ⟩ 𝔼⟨C(σ¹, σ²)⟩| ≤
𝔼⟨|g - 𝔼⟨g⟩|⟩`. -/
theorem abs_gibbs_replica_defect_le [DecidableEq R] (hX : ∀ a, AEMeasurable (fun ω => X ω a) P₀)
    (hg : HasGaussianLaw (fun ω a => g a ω) P) (hg0 : ∀ a, ∫ ω, g a ω ∂P = 0)
    (hC : ∀ a b, C a b = ∫ ω, g a ω * g b ω ∂P) (hC1 : ∀ a, C a a = 1) {x m : ℝ}
    (hxs : 0 ≤ x * s) {G : Ω₀ × Ω → Measure α}
    (hG : ∀ ω, G ω = Measure.count.tilted fun a => X ω.1 a + x * (s * g a ω.2))
    (hm : m = ∫ ω, ∫ a, g a ω.2 ∂G ω ∂(P₀.prod P)) (r₀ : R) {Φ : (R → α) → ℝ}
    (hΦ : ∀ σ, |Φ σ| ≤ 1) :
    x * s * |(∫ ω, ∫ τ, Φ (fun r => τ (some r)) *
          (∑ r ∈ univ.erase r₀, C (τ (some r₀)) (τ (some r)) -
            Fintype.card R * C (τ (some r₀)) (τ none)) ∂(Measure.pi fun _ : Option R => G ω)
              ∂(P₀.prod P)) +
        (∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => G ω) ∂(P₀.prod P)) *
        ∫ ω, ∫ τ, C (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => G ω) ∂(P₀.prod P)| ≤
      ∫ ω, ∫ a, |g a ω.2 - m| ∂G ω ∂(P₀.prod P) := by
  have hP := hg.isProbabilityMeasure
  have hgi : ∀ a, Integrable (fun ω : Ω₀ × Ω => g a ω.2) (P₀.prod P) := fun a =>
    (hg.eval a).integrable.comp_snd P₀
  obtain rfl : G = fun ω => Measure.count.tilted fun a => X ω.1 a + x * (s * g a ω.2) := funext hG
  have hE : ∀ a, AEMeasurable (fun ω : Ω₀ × Ω => X ω.1 a + x * (s * g a ω.2)) (P₀.prod P) :=
    fun a => (hX a).comp_fst.add (((hgi a).aemeasurable.const_mul s).const_mul x)
  set G : Ω₀ × Ω → Measure α := fun ω =>
    Measure.count.tilted fun a => X ω.1 a + x * (s * g a ω.2)
  have hprob : ∀ ω, IsProbabilityMeasure (G ω) := fun ω => isProbabilityMeasure_tilted .of_finite
  set A : ℝ := ∫ ω, ∫ τ, Φ (fun r => τ (some r)) *
    (∑ r ∈ univ.erase r₀, C (τ (some r₀)) (τ (some r)) -
      Fintype.card R * C (τ (some r₀)) (τ none)) ∂(Measure.pi fun _ : Option R => G ω) ∂(P₀.prod P)
  set F : ℝ := ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => G ω) ∂(P₀.prod P)
  -- integration by parts, with the term `C(σ^{r₀}, σ^{r₀}) = 1` split off
  have hsplit : ∀ ω, ∫ τ, Φ (fun r => τ (some r)) * (∑ r, C (τ (some r₀)) (τ (some r)) -
        Fintype.card R * C (τ (some r₀)) (τ none)) ∂(Measure.pi fun _ : Option R => G ω) =
      ∫ σ, Φ σ ∂(Measure.pi fun _ : R => G ω) + ∫ τ, Φ (fun r => τ (some r)) *
        (∑ r ∈ univ.erase r₀, C (τ (some r₀)) (τ (some r)) -
          Fintype.card R * C (τ (some r₀)) (τ none)) ∂(Measure.pi fun _ : Option R => G ω) :=
    fun ω => by
      have h1 := SpinGlasses.integral_pi_option_mul_sub (fun a => X ω.1 a + x * (s * g a ω.2))
        Φ (fun _ => 1) (fun _ _ => 0) 0
      simp only [zero_mul, sub_zero, mul_one] at h1
      rw [← h1, ← integral_add .of_finite .of_finite]
      refine integral_congr_ae (ae_of_all _ fun τ => ?_)
      simp only
      rw [← add_sum_erase _ _ (mem_univ r₀), hC1]
      ring
  have hA : ∫ ω, ∫ σ, Φ σ * g (σ r₀) ω.2 ∂(Measure.pi fun _ : R => G ω) ∂(P₀.prod P) =
      x * s * (F + A) := by
    have hibp := integral_prod_gibbs_replica_average_gaussian hX hg hg0 hC (x * s) r₀ Φ
    simp only [mul_assoc x s] at hibp
    rw [mul_assoc]
    refine hibp.trans ?_
    congr 2
    exact (integral_congr_ae (ae_of_all _ hsplit)).trans (integral_add
      (integrable_integral_pi_count_tilted_det hE _) (integrable_integral_pi_count_tilted_det hE _))
  have hD : x * s * (A + F * ∫ ω, ∫ τ, C (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => G ω)
      ∂(P₀.prod P)) = ∫ ω, ∫ σ, Φ σ * (g (σ r₀) ω.2 - m) ∂(Measure.pi fun _ : R => G ω)
        ∂(P₀.prod P) := by
    have h1 : ∀ ω, ∫ σ, Φ σ * (g (σ r₀) ω.2 - m) ∂(Measure.pi fun _ : R => G ω) =
        ∫ σ, Φ σ * g (σ r₀) ω.2 ∂(Measure.pi fun _ : R => G ω) -
          m * ∫ σ, Φ σ ∂(Measure.pi fun _ : R => G ω) := fun ω => by
      rw [← integral_const_mul, ← integral_sub .of_finite .of_finite]
      exact integral_congr_ae (ae_of_all _ fun σ => by ring)
    simp only [h1]
    rw [integral_sub (integrable_integral_pi_count_tilted_mul_apply hE hgi Φ r₀)
      ((integrable_integral_pi_count_tilted_det hE Φ).const_mul _), integral_const_mul, hA, hm,
      integral_gibbs_average_gaussian_perturbation hX hg hg0 hC hC1]
    ring
  have hev : ∀ ω, ∫ a, |g a ω.2 - m| ∂G ω =
      ∫ σ, 1 * |g (σ r₀) ω.2 - m| ∂(Measure.pi fun _ : R => G ω) := fun ω => by
    simp only [one_mul]
    exact (integral_comp_eval (μ := fun _ : R => G ω) (i := r₀)
      (f := fun a => |g a ω.2 - m|) (by fun_prop)).symm
  rw [← abs_of_nonneg hxs, ← abs_mul, hD]
  simp only [hev]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (integrable_integral_pi_count_tilted_mul_apply hE
      (fun a => ((hgi a).sub (integrable_const _)).abs) (fun _ => 1) r₀) (ae_of_all _ fun ω => ?_))
  refine abs_integral_le_integral_abs.trans (integral_mono .of_finite .of_finite fun σ => ?_)
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_right (hΦ σ) (abs_nonneg _)

/-- **The Ghirlanda–Guerra identities on average over the coefficient of the perturbation**
(Panchenko, Eq. (3.37)).  In the situation of `intervalIntegral_integral_abs_sub_gaussian_le`, let
`|Φ| ≤ 1` be a function of `n = |R|` replicas. The defect
`𝔼⟨Φ (∑_{r ≠ r₀} C(σ^{r₀}, σʳ) - n C(σ^{r₀}, σ^{n+1}))⟩ + 𝔼⟨Φ⟩ 𝔼⟨C(σ¹, σ²)⟩`, integrated in
absolute value over `x ∈ [1, 2]`, is at most `(2 + 27 √v) / s`. -/
theorem intervalIntegral_abs_gibbs_replica_defect_le [Fintype α] [DecidableEq R]
    (hX : ∀ a, AEMeasurable (fun ω => X ω a) P₀)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (X ω a))) P₀)
    (hg : HasGaussianLaw (fun ω a => g a ω) P) (hg0 : ∀ a, ∫ ω, g a ω ∂P = 0)
    (hC : ∀ a b, C a b = ∫ ω, g a ω * g b ω ∂P) (hC1 : ∀ a, C a a = 1) (hs : 0 < s)
    (hv0 : 0 < v) (hvs : v ≤ s ^ 2) {φ : ℝ → Ω₀ × Ω → ℝ}
    (hφ : ∀ x ω, φ x ω = Real.log (∑ a, Real.exp (X ω.1 a + x * (s * g a ω.2))))
    (hv : ∀ x ∈ Set.Icc 0 3, ∫ ω, |φ x ω - ∫ ω', φ x ω' ∂(P₀.prod P)| ∂(P₀.prod P) ≤ v)
    {G : ℝ → Ω₀ × Ω → Measure α}
    (hG : ∀ x ω, G x ω = Measure.count.tilted fun a => X ω.1 a + x * (s * g a ω.2))
    (r₀ : R) {Φ : (R → α) → ℝ} (hΦ : ∀ σ, |Φ σ| ≤ 1) :
    ∫ x in (1 : ℝ)..2, |(∫ ω, ∫ τ, Φ (fun r => τ (some r)) *
          (∑ r ∈ univ.erase r₀, C (τ (some r₀)) (τ (some r)) -
            Fintype.card R * C (τ (some r₀)) (τ none)) ∂(Measure.pi fun _ : Option R => G x ω)
              ∂(P₀.prod P)) +
        (∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => G x ω) ∂(P₀.prod P)) *
        ∫ ω, ∫ τ, C (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => G x ω) ∂(P₀.prod P)| ≤
      (2 + 27 * √v) / s := by
  obtain ⟨hKi, hK⟩ := intervalIntegral_integral_abs_sub_gaussian_le hX hZ hg hg0 hC hC1 hs hv0 hvs
    hφ hv fun _ => rfl
  rw [le_div_iff₀' hs, ← intervalIntegral.integral_const_mul]
  refine le_trans ?_ hK
  simp only [intervalIntegral.integral_of_le one_le_two]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
    (by rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le one_le_two] at hKi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have h := abs_gibbs_replica_defect_le hX hg hg0 hC hC1 (x := x) (s := s)
    (by have := hx.1; positivity) (hG x) rfl r₀ hΦ
  simp only [← hG]
  refine le_trans ?_ h
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hx.1.le

end ProbabilityTheory
