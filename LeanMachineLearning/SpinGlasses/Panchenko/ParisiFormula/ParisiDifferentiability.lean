/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
public import LeanMachineLearning.ForMathlib.Analysis.Convex.Semiconcave
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MatrixPosSemidef
public import LeanMachineLearning.SpinGlasses.Gaussian.CovarianceDependence
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFormula
public import Mathlib.Analysis.Convex.FunctionTopology

/-!
# The Parisi formula is differentiable in the parameters of the model

Consider the mixed `p`-spin models with the covariances `N ∑ₚ (a p + t² b p) R^p`, where `a` and `b`
are nonnegative and `t` is a real parameter. In the book only one coefficient depends on the
parameter: `t = β_p`. The Parisi formula, as a function of `t`, has two properties.

* It is convex, because it is the limit of the free energies, which are convex.
* It is semiconcave: it becomes concave on `[-T, T]` if a multiple of `t²` is subtracted. This holds
  for the Parisi functional of every order parameter, with the same multiple, so it holds for the
  infimum.

So the Parisi formula is differentiable. Then the derivatives of the free energies converge to its
derivative. By Gaussian integration by parts these derivatives are
`t (η(1) - 𝔼⟨η(R₁₂)⟩)` with `η(x) = ∑ₚ b p x^p`, so the derivative of the Parisi formula determines
the mean of `η` under every limit law of the overlap.

The book bounds the second derivative of the Parisi functional in `β_p`. Here the semiconcavity is
proved without second derivatives: the derivative of a free energy in `t` is `t` times a Gibbs
average, and this average is Lipschitz in the covariance.

## Main declarations

* `SpinGlasses.concaveOn_parisiFunctional_sub`: Lemma 3.5.
* `SpinGlasses.concaveOn_parisiInfimum_sub`: the same for the infimum.
* `SpinGlasses.convexOn_and_hasDerivAt_free_energy_coeff`: the derivative of the free energy.
* `SpinGlasses.differentiable_parisiInfimum_coeff`, `SpinGlasses.deriv_parisiInfimum_coeff_eq`:
  Theorem 3.7 for a general direction `b`.
* `SpinGlasses.tendsto_mul_sub_integral_overlap_deriv_parisiInfimum`: the derivatives of the free
  energies converge.
* `SpinGlasses.hasDerivAt_parisiInfimum_update`: Theorem 3.7 for one parameter `β_p`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.7.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- The infimum of the Parisi functional for the model with the covariance `N ∑ₚ c p R^p`. -/
scoped notation "parisiInfimum[" c "]" =>
  parisiInfimum (fun x : ℝ => ∑' p : ℕ, (p : ℝ) * c p * x ^ (p - 1))
    fun x : ℝ => x * (∑' p : ℕ, (p : ℝ) * c p * x ^ (p - 1)) - ∑' p : ℕ, c p * x ^ p

/-- **Semiconcavity for a countable weighted family of finite systems.** The finite set in
`concaveOn_integral_log_sum_exp_sub_of_covariance` is replaced by the product of a countable set `A`
with positive weights of finite sum, and a finite set `S`. The functions `C` and `K` are covariances
on every finite subset. -/
theorem concaveOn_integral_log_tsum_mul_sum_exp_sub_of_covariance {A S : Type*} [Countable A]
    [Nonempty A] [Fintype S] [Nonempty S] {Ω : ℝ → Type*} [∀ t, MeasurableSpace (Ω t)]
    {P : ∀ t, Measure (Ω t)} {Z : ∀ t, A × S → Ω t → ℝ} {C K : A × S → A × S → ℝ}
    (hC : ∀ F : Finset A, (Matrix.of fun x y : F × S => C (x.1, x.2) (y.1, y.2)).PosSemidef)
    (hK : ∀ F : Finset A, (Matrix.of fun x y : F × S => K (x.1, x.2) (y.1, y.2)).PosSemidef)
    (hZ : ∀ t, IsGaussianProcess (Z t) (P t)) (hZ0 : ∀ t x, ∫ ω, Z t x ω ∂P t = 0)
    (hZc : ∀ t x y, ∫ ω, Z t x ω * Z t y ω ∂P t = C x y + t ^ 2 * K x y) {κ v : ℝ}
    (hκ : ∀ x y, |K x y| ≤ κ) (hv : ∀ x, C x x ≤ v) {w : A → ℝ} (hw0 : ∀ a, 0 < w a)
    (hw : Summable w) (T : ℝ) :
    ConcaveOn ℝ (Icc (-T) T) fun t =>
      ∫ ω, Real.log (∑' a, w a * ∑ s, Real.exp (Z t (a, s) ω)) ∂P t -
        (κ + 20 * κ ^ 2 * T ^ 2) * t ^ 2 := by
  let a₀ := Classical.arbitrary A
  have hlim : ∀ t, Tendsto (fun F : Finset A => ∫ ω, Real.log (∑ a ∈ F, w a *
      ∑ s, Real.exp (Z t (a, s) ω)) ∂P t - (κ + 20 * κ ^ 2 * T ^ 2) * t ^ 2) atTop
      (𝓝 (∫ ω, Real.log (∑' a, w a * ∑ s, Real.exp (Z t (a, s) ω)) ∂P t -
        (κ + 20 * κ ^ 2 * T ^ 2) * t ^ 2)) := fun t =>
    (integrable_log_tsum_mul_sum_exp (v := v + t ^ 2 * κ)
      (fun a s => (hZ t).hasGaussianLaw_eval (a, s)) (fun a s => by
        simp_rw [sq (Z t _ _), hZc]
        exact add_le_add (hv _) (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hκ _ _))
          (sq_nonneg t)))
      (fun a => (hw0 a).le) hw (hw0 a₀)).2.sub_const _
  refine isClosed_setOfPred_concaveOn.mem_of_tendsto (tendsto_pi_nhds.2 hlim) ?_
  filter_upwards [eventually_ge_atTop {a₀}] with F hF
  have : Nonempty F := ⟨a₀, Finset.singleton_subset_iff.1 hF⟩
  let : MeasurableSpace (F × S) := ⊤
  have : DiscreteMeasurableSpace (F × S) := ⟨fun _ => trivial⟩
  let e : F × S → A × S := fun x => (x.1, x.2)
  refine (concaveOn_integral_log_sum_exp_sub_of_covariance (Z := fun t x => Z t (e x)) (hC F) (hK F)
    (fun t => ((hZ t).comp_right e).hasGaussianLaw_pi) (fun t x => hZ0 t _)
    (fun t x y => hZc t _ _) (fun x y => hκ _ _) (fun x => Real.log (w x.1)) T).congr
    fun t _ => congrArg (· - _) (integral_congr_ae (ae_of_all _ fun ω => ?_))
  simp only [e, Fintype.sum_prod_type, Real.exp_add, Real.exp_log (hw0 _), ← Finset.sum_mul]
  rw [← Finset.sum_coe_sort F]
  simp only [mul_comm]

/-- **Semiconcavity for fixed weights on the leaves.**  The energy is linear in the spins, and the
external field at every site is an independent copy of a Gaussian field on the leaves with the
covariance `ψ t (q(α ∧ β))`, where `ψ t = ψ₀ + t² ψ₁` on `[0, 1]`. -/
theorem concaveOn_integral_log_tsum_mul_sum_exp_siteField_sub {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ} {q : ℕ → ℝ} (hq : MonotoneOn q (Iic r)) (hq0 : q 0 = 0) (hqr : q r = 1)
    {ψ₀ ψ₁ : ℝ → ℝ} (h0 : 0 ≤ ψ₀ 0) (h1 : 0 ≤ ψ₁ 0) (hψ₀ : MonotoneOn ψ₀ (Icc 0 1))
    (hψ₁ : MonotoneOn ψ₁ (Icc 0 1)) {ψ : ℝ → ℝ → ℝ}
    (hψ : ∀ t, ∀ x ∈ Icc (0 : ℝ) 1, ψ t x = ψ₀ x + t ^ 2 * ψ₁ x) {w : (Fin r → ℕ) → ℝ}
    (hw0 : ∀ α, 0 < w α) (hw : Summable w) (T : ℝ) :
    ConcaveOn ℝ (Icc (-T) T) fun t =>
      ∫ z, Real.log (∑' α, w α * ∑ σ : ι → ℤˣ, Real.exp
        ((√(ψ t (q 0)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 + ∑ i : Fin r,
          (√(ψ t (q (i + 1)) - ψ t (q i)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ leafLabel z.2 α i))
        ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod
          labelLaw(fun _ => Measure.pi fun _ : ι => gaussianReal 0 1)) -
        (Fintype.card ι * ψ₁ 1 + 20 * (Fintype.card ι * ψ₁ 1) ^ 2 * T ^ 2) * t ^ 2 := by
  have hqI : ∀ p ≤ r, q p ∈ Icc (0 : ℝ) 1 := fun p hp =>
    ⟨hq0 ▸ hq (mem_Iic.2 r.zero_le) hp p.zero_le, hqr ▸ hq hp (mem_Iic.2 le_rfl) hp⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  let s : (ι → ℤˣ) → ι → ℝ := fun σ i => ((σ i : ℤ) : ℝ)
  have hs : ∀ σ τ, |s σ ⬝ᵥ s τ| ≤ Fintype.card ι := fun σ τ =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ =>
      (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (abs_units_cast_le_one _)).trans
        (abs_units_cast_le_one _))).trans_eq (by simp))
  -- the covariance of the fields is `(s ⬝ s') ψ(q(α ∧ β))`
  have hc : ∀ {ψ : ℝ → ℝ}, 0 ≤ ψ 0 → MonotoneOn ψ (Icc 0 1) → ∀ x y : (Fin r → ℕ) × (ι → ℤˣ), _ :=
    fun {ψ} h h' x y => integral_siteField_mul (q := q) (ψ := ψ) (by rwa [hq0]) (fun p hp =>
      h' (hqI p hp.le) (hqI (p + 1) hp) (hq hp.le (mem_Iic.2 hp) p.le_succ)) (s x.2) (s y.2) x.1 y.1
  have hbd : ∀ {ψ : ℝ → ℝ}, 0 ≤ ψ 0 → MonotoneOn ψ (Icc 0 1) → ∀ x y : (Fin r → ℕ) × (ι → ℤˣ),
      |s x.2 ⬝ᵥ s y.2 * ψ (q (Fin.prefixOverlap x.1 y.1))| ≤ Fintype.card ι * ψ 1 :=
    fun {ψ} h h' x y => by
      have hx := hqI _ (Fin.is_le (Fin.prefixOverlap x.1 y.1))
      have h2 := h.trans (h' h01 hx hx.1)
      rw [abs_mul, abs_of_nonneg h2]
      exact mul_le_mul (hs _ _) (h' hx (right_mem_Icc.2 zero_le_one) hx.2) h2 (Nat.cast_nonneg _)
  have hpsd : ∀ {ψ : ℝ → ℝ}, 0 ≤ ψ 0 → MonotoneOn ψ (Icc 0 1) → ∀ F : Finset (Fin r → ℕ),
      (Matrix.of fun x y : F × (ι → ℤˣ) =>
        s x.2 ⬝ᵥ s y.2 * ψ (q (Fin.prefixOverlap x.1.1 y.1.1))).PosSemidef := fun {ψ} h h' F => by
    convert Matrix.posSemidef_covariance_of_memLp _ _ fun x : F × (ι → ℤˣ) =>
      ((isGaussianProcess_siteField (r := r) (q := q) ψ s).hasGaussianLaw_eval (x.2, x.1.1)).memLp_two
      using 1
    ext x y
    refine (hc h h' (x.1, x.2) (y.1, y.2)).symm.trans ?_
    simp only [Matrix.of_apply, integral_siteField, mul_zero, sub_zero]
  refine concaveOn_integral_log_tsum_mul_sum_exp_sub_of_covariance (v := Fintype.card ι * ψ₀ 1)
    (C := fun x y => s x.2 ⬝ᵥ s y.2 * ψ₀ (q (Fin.prefixOverlap x.1 y.1)))
    (K := fun x y => s x.2 ⬝ᵥ s y.2 * ψ₁ (q (Fin.prefixOverlap x.1 y.1))) (hpsd h0 hψ₀) (hpsd h1 hψ₁)
    (fun t => (isGaussianProcess_siteField (r := r) (q := q) (ψ t) s).comp_right Prod.swap)
    (fun t x => integral_siteField (ψ t) (s x.2) x.1) (fun t x y => ?_) (hbd h1 hψ₁)
    (fun x => (le_abs_self _).trans (hbd h0 hψ₀ x x)) hw0 hw T
  refine (hc (ψ := ψ t) (by rw [hψ t 0 h01]; positivity) (fun x hx y hy hxy => ?_) x y).trans ?_
  · rw [hψ t x hx, hψ t y hy]
    exact add_le_add (hψ₀ hx hy hxy) (mul_le_mul_of_nonneg_left (hψ₁ hx hy hxy) (sq_nonneg t))
  · rw [hψ t _ (hqI _ (Fin.is_le _))]
    ring

/-- **The Parisi functional is semiconcave in the parameters of the model** (Panchenko, Lemma 3.5).
Let `ξ' = ψ₀ + t² ψ₁` and `θ = θ₀ + t² θ₁` on `[0, 1]`, with `ψ₀`, `ψ₁`, `θ₁` nondecreasing on
`[0, 1]` and `ψ₀ 0, ψ₁ 0 ≥ 0`. Then `𝓟(ζ, q)` minus a multiple of `t²` is concave in `t ∈ [-T, T]`,
and the multiple depends only on `ψ₁ 1` and `T`. The model of the book with the parameter `t = β_p`
is the case `ψ₁ x = p x^(p - 1)` and `θ₁ x = (p - 1) x^p`. -/
theorem concaveOn_parisiFunctional_sub {r : ℕ} {ζ q : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Iio r)) (hq : MonotoneOn q (Iic r))
    (hq0 : q 0 = 0) (hqr : q r = 1) {ψ₀ ψ₁ θ₀ θ₁ : ℝ → ℝ} (h0 : 0 ≤ ψ₀ 0) (h1 : 0 ≤ ψ₁ 0)
    (hψ₀ : MonotoneOn ψ₀ (Icc 0 1)) (hψ₁ : MonotoneOn ψ₁ (Icc 0 1)) (hθ₁ : MonotoneOn θ₁ (Icc 0 1))
    {ψ θ : ℝ → ℝ → ℝ} (hψ : ∀ t, ∀ x ∈ Icc (0 : ℝ) 1, ψ t x = ψ₀ x + t ^ 2 * ψ₁ x)
    (hθ : ∀ t, ∀ x ∈ Icc (0 : ℝ) 1, θ t x = θ₀ x + t ^ 2 * θ₁ x) (T : ℝ) :
    ConcaveOn ℝ (Icc (-T) T) fun t => parisiFunctional (ψ t) (θ t) r ζ q -
      (ψ₁ 1 + 20 * ψ₁ 1 ^ 2 * T ^ 2) * t ^ 2 := by
  have hqI : ∀ p ≤ r, q p ∈ Icc (0 : ℝ) 1 := fun p hp =>
    ⟨hq0 ▸ hq (mem_Iic.2 r.zero_le) hp p.zero_le, hqr ▸ hq hp (mem_Iic.2 le_rfl) hp⟩
  have key : ∀ᵐ u ∂cascadeLaw(ζ), ConcaveOn ℝ (Icc (-T) T) fun t =>
      ∫ z, Real.log (∑' α, cascadeWeight(r, u; α) * ∑ σ : Unit → ℤˣ, Real.exp
        ((√(ψ t (q 0)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 + ∑ i : Fin r,
          (√(ψ t (q (i + 1)) - ψ t (q i)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ leafLabel z.2 α i))
        ∂((Measure.pi fun _ : Unit => gaussianReal 0 1).prod
          labelLaw(fun _ => Measure.pi fun _ : Unit => gaussianReal 0 1)) -
        (ψ₁ 1 + 20 * ψ₁ 1 ^ 2 * T ^ 2) * t ^ 2 := by
    filter_upwards [ae_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono HasLaw.id] with u hu
    simpa only [Fintype.card_unit, Nat.cast_one, one_mul, id] using
      concaveOn_integral_log_tsum_mul_sum_exp_siteField_sub (ι := Unit) hq hq0 hqr h0 h1 hψ₀ hψ₁ hψ
        hu.1 hu.2.summable T
  have hfree := fun t : ℝ => integral_log_tsum_cascadeWeight_mul_sum_exp_siteField hζ0 hζ1 hmono
    (ι := Unit) (√(ψ t (q 0))) fun p => √(ψ t (q (p + 1)) - ψ t (q p))
  have hfirst := integral_concaveOn_of_integrand_ae (convex_Icc (-T) T) key
    fun t _ => (hfree t).1.sub (integrable_const _)
  have hsecond : ConcaveOn ℝ (Icc (-T) T) fun t : ℝ =>
      -((∑ p ∈ Finset.range r, ζ p * (θ₁ (q (p + 1)) - θ₁ (q p))) / 2) * t ^ 2 := by
    have hB : 0 ≤ (∑ p ∈ Finset.range r, ζ p * (θ₁ (q (p + 1)) - θ₁ (q p))) / 2 :=
      div_nonneg (Finset.sum_nonneg fun p hp => by
        have hp := Finset.mem_range.1 hp
        exact mul_nonneg (hζ0 p hp).le (sub_nonneg.2 (hθ₁ (hqI p hp.le) (hqI (p + 1) hp)
          (hq hp.le (mem_Iic.2 hp) p.le_succ)))) zero_le_two
    exact (((even_two.convexOn_pow (𝕜 := ℝ)).subset (subset_univ _)
      (convex_Icc (-T) T)).smul hB).neg.congr fun t _ => (neg_mul _ _).symm
  refine ((hfirst.add hsecond).add_const
    (-((∑ p ∈ Finset.range r, ζ p * (θ₀ (q (p + 1)) - θ₀ (q p))) / 2))).congr fun t _ => ?_
  have e1 := (hfree t).2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at e1
  have e2 : ∑ p ∈ Finset.range r, ζ p * (θ t (q (p + 1)) - θ t (q p)) =
      ∑ p ∈ Finset.range r, ζ p * (θ₀ (q (p + 1)) - θ₀ (q p)) +
        t ^ 2 * ∑ p ∈ Finset.range r, ζ p * (θ₁ (q (p + 1)) - θ₁ (q p)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp := Finset.mem_range.1 hp
    rw [hθ t _ (hqI p hp.le), hθ t _ (hqI (p + 1) hp)]
    ring
  simp only [Pi.add_apply, parisiFunctional, e2, ← e1]
  rw [integral_sub (hfree t).1 (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- **The infimum of the Parisi functional is semiconcave in the parameters of the model.** The
functions are those of `concaveOn_parisiFunctional_sub`, and they are continuous on `[-1, 1]`, so
that the infimum is finite. -/
theorem concaveOn_parisiInfimum_sub {ψ₀ ψ₁ θ₀ θ₁ : ℝ → ℝ} (h0 : 0 ≤ ψ₀ 0) (h1 : 0 ≤ ψ₁ 0)
    (hψ₀ : MonotoneOn ψ₀ (Icc 0 1)) (hψ₁ : MonotoneOn ψ₁ (Icc 0 1)) (hθ₀ : MonotoneOn θ₀ (Icc 0 1))
    (hθ₁ : MonotoneOn θ₁ (Icc 0 1)) (hθ₀0 : θ₀ 0 = 0) (hθ₁0 : θ₁ 0 = 0) {ψ θ : ℝ → ℝ → ℝ}
    (hψ : ∀ t, ∀ x ∈ Icc (0 : ℝ) 1, ψ t x = ψ₀ x + t ^ 2 * ψ₁ x)
    (hθ : ∀ t, ∀ x ∈ Icc (0 : ℝ) 1, θ t x = θ₀ x + t ^ 2 * θ₁ x)
    (hψc : ∀ t, ContinuousOn (ψ t) (Icc (-1) 1)) (hθc : ∀ t, ContinuousOn (θ t) (Icc (-1) 1))
    (T : ℝ) :
    ConcaveOn ℝ (Icc (-T) T) fun t => parisiInfimum (ψ t) (θ t) -
      (ψ₁ 1 + 20 * ψ₁ 1 ^ 2 * T ^ 2) * t ^ 2 := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hm : ∀ {f₀ f₁ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}, MonotoneOn f₀ (Icc 0 1) → MonotoneOn f₁ (Icc 0 1) →
      (∀ t, ∀ x ∈ Icc (0 : ℝ) 1, f t x = f₀ x + t ^ 2 * f₁ x) → ∀ t, MonotoneOn (f t) (Icc 0 1) :=
    fun h h' hf t x hx y hy hxy => by
      rw [hf t x hx, hf t y hy]
      exact add_le_add (h hx hy hxy) (mul_le_mul_of_nonneg_left (h' hx hy hxy) (sq_nonneg t))
  have hglb := fun t => isGLB_parisiInfimum (hψc t) (hθc t) (hm hψ₀ hψ₁ hψ t) (hm hθ₀ hθ₁ hθ t)
    (by rw [hψ t 0 h01]; positivity) (by rw [hθ t 0 h01, hθ₀0, hθ₁0]; ring)
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  rw [le_sub_iff_add_le]
  refine (hglb _).2 ?_
  rintro _ ⟨r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr, rfl⟩
  rw [← le_sub_iff_add_le]
  refine le_trans ?_ ((concaveOn_parisiFunctional_sub hζ0 hζ1 hmono hq.monotoneOn hq0 hqr h0 h1 hψ₀
    hψ₁ hθ₁ hψ hθ T).2 hx hy ha hb hab)
  simp only [smul_eq_mul]
  gcongr <;> exact (hglb _).1 ⟨r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr, rfl⟩

/-- The covariance of a mixed `p`-spin model is a positive semidefinite matrix. -/
theorem posSemidef_natCast_mul_tsum_overlap {u : ℕ → ℝ} (h0 : ∀ p, 0 ≤ u p) (h : Summable u)
    (N : ℕ) : (Matrix.of fun σ τ : Fin N → ℤˣ =>
      (N : ℝ) * ∑' p, u p * overlap[N, σ, τ] ^ p).PosSemidef := by
  convert ((Matrix.posSemidef_of_const_mul_dotProduct (fun (σ : Fin N → ℤˣ) i => ((σ i : ℤ) : ℝ))
    (c := (N : ℝ)⁻¹) (by positivity)).map_tsum_mul_pow h0 (fun p => p) fun σ τ =>
      summable_mul_pow_of_mem_Icc h.abs (abs_le.1 (abs_inv_mul_units_dotProduct_le_one (by simp) σ
        τ)) _).smul (N.cast_nonneg (α := ℝ)) using 1
  ext σ τ
  simp

section Coefficients

variable {a b : ℕ → ℝ} {c : ℝ → ℕ → ℝ} (ha0 : ∀ p, 0 ≤ a p) (hb0 : ∀ p, 0 ≤ b p) (ha00 : a 0 = 0)
  (hb00 : b 0 = 0) (ha : Summable fun p : ℕ => p * a p) (hb : Summable fun p : ℕ => p * b p)
  (hc : ∀ t p, c t p = a p + t ^ 2 * b p)

include ha0 hb0 ha00 hb00 ha hb hc

/-- The Parisi formula is semiconcave in `t` for the models with the coefficients `a p + t² b p`. -/
theorem concaveOn_parisiInfimum_coeff_sub (T : ℝ) :
    ConcaveOn ℝ (Icc (-T) T) fun t => parisiInfimum[c t] -
      (∑' p : ℕ, p * b p + 20 * (∑' p : ℕ, p * b p) ^ 2 * T ^ 2) * t ^ 2 := by
  have hI : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → x ∈ Icc (-1 : ℝ) 1 := fun hx =>
    ⟨by linarith [hx.1], hx.2⟩
  have hs : ∀ {u : ℕ → ℝ}, (∀ p, 0 ≤ u p) → (Summable fun p : ℕ => p * u p) → Summable u :=
    fun h0 h => summable_of_summable_natCast_mul_abs (by simpa only [abs_of_nonneg (h0 _)] using h)
  have hlin : ∀ {u v w : ℕ → ℝ} (m : ℕ → ℕ) {s : ℝ}, Summable u → Summable v →
      (∀ p, w p = u p + s * v p) → ∀ x ∈ Icc (0 : ℝ) 1,
      ∑' p, w p * x ^ m p = ∑' p, u p * x ^ m p + s * ∑' p, v p * x ^ m p :=
    fun m s hu hv hw x hx => by
      rw [← tsum_mul_left, ← (summable_mul_pow_of_mem_Icc hu.abs (hI hx) m).tsum_add
        ((summable_mul_pow_of_mem_Icc hv.abs (hI hx) m).mul_left s)]
      exact tsum_congr fun p => by rw [hw]; ring
  have hsub := fun {u : ℕ → ℝ} (h0 : ∀ p, 0 ≤ u p) (h : Summable fun p : ℕ => p * u p) =>
    fun x hx y hy => tsum_mul_pow_add_mul_sub_le h0 h (x := x) (y := y) hx hy
  have h0 : ∀ {u : ℕ → ℝ}, (∀ p, 0 ≤ u p) → 0 ≤ ∑' p : ℕ, (p : ℝ) * u p * 0 ^ (p - 1) :=
    fun h => tsum_nonneg fun p => mul_nonneg (mul_nonneg p.cast_nonneg (h p)) (by positivity)
  have h00 : ∀ {u : ℕ → ℝ}, u 0 = 0 →
      (0 : ℝ) * (∑' p : ℕ, (p : ℝ) * u p * 0 ^ (p - 1)) - ∑' p : ℕ, u p * 0 ^ p = 0 := fun h => by
    rw [zero_mul, zero_sub, neg_eq_zero]
    exact (tsum_congr fun p => by rcases p with _ | p <;> simp [h]).trans tsum_zero
  have hcs : ∀ t, Summable fun p : ℕ => p * c t p := fun t =>
    (ha.add (hb.mul_left (t ^ 2))).congr fun p => by rw [hc]; ring
  have hcs' : ∀ t, Summable (c t) := fun t =>
    ((hs ha0 ha).add ((hs hb0 hb).mul_left (t ^ 2))).congr fun p => (hc t p).symm
  have key := concaveOn_parisiInfimum_sub (ψ₀ := fun x => ∑' p : ℕ, (p : ℝ) * a p * x ^ (p - 1))
    (ψ₁ := fun x => ∑' p : ℕ, (p : ℝ) * b p * x ^ (p - 1))
    (θ₀ := fun x => x * (∑' p : ℕ, (p : ℝ) * a p * x ^ (p - 1)) - ∑' p : ℕ, a p * x ^ p)
    (θ₁ := fun x => x * (∑' p : ℕ, (p : ℝ) * b p * x ^ (p - 1)) - ∑' p : ℕ, b p * x ^ p)
    (ψ := fun t x => ∑' p : ℕ, (p : ℝ) * c t p * x ^ (p - 1))
    (θ := fun t x => x * (∑' p : ℕ, (p : ℝ) * c t p * x ^ (p - 1)) - ∑' p : ℕ, c t p * x ^ p)
    (h0 ha0) (h0 hb0) (fun x hx y hy hxy => (mul_sub_le_of_subgradient (hsub ha0 ha) hx hy hxy).1)
    (fun x hx y hy hxy => (mul_sub_le_of_subgradient (hsub hb0 hb) hx hy hxy).1)
    (fun x hx y hy hxy => (mul_sub_le_of_subgradient (hsub ha0 ha) hx hy hxy).2)
    (fun x hx y hy hxy => (mul_sub_le_of_subgradient (hsub hb0 hb) hx hy hxy).2) (h00 ha00)
    (h00 hb00) (fun t => hlin _ (s := t ^ 2) ha hb fun p => by rw [hc]; ring) (fun t x hx => ?_)
    (fun t => continuousOn_tsum_mul_pow (hcs t).abs _)
    (fun t => (continuousOn_id.mul (continuousOn_tsum_mul_pow (hcs t).abs _)).sub
      (continuousOn_tsum_mul_pow (hcs' t).abs _)) T
  · simpa only [one_pow, mul_one] using key
  · rw [hlin (fun p => p - 1) (s := t ^ 2) ha hb (fun p => by rw [hc]; ring) x hx,
      hlin (fun p => p) (hs ha0 ha) (hs hb0 hb) (hc t) x hx]
    ring

omit ha00 hb00 in
/-- **The free energy along a path of models.** Let `H t` be centered Gaussian Hamiltonians on
`{-1, 1}^N` with the covariances `N ∑ₚ c t p R^p`, `c t p = a p + t² b p`. Then the free energy is
convex in `t`, and its derivative is `t (η(1) - 𝔼⟨η(R₁₂)⟩)`, where `η(x) = ∑ₚ b p x^p`. The case
of one parameter `t = β_p` is Eq. (3.98) of Panchenko. -/
theorem convexOn_and_hasDerivAt_free_energy_coeff {N : ℕ} (hN : 0 < N) {Ω : ℝ → Type*}
    [∀ t, MeasurableSpace (Ω t)] {P : ∀ t, Measure (Ω t)} {H : ∀ t, Ω t → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ t, HasGaussianLaw (fun ω σ => H t ω σ) (P t)) (hH0 : ∀ t σ, ∫ ω, H t ω σ ∂P t = 0)
    (hHc : ∀ t σ τ, ∫ ω, H t ω σ * H t ω τ ∂P t = N * ∑' p, c t p * overlap[N, σ, τ] ^ p) :
    ConvexOn ℝ univ (fun t => (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (H t ω σ)) ∂P t) ∧
      ∀ t, HasDerivAt (fun t => (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (H t ω σ)) ∂P t)
        (t * (∑' p, b p - ∫ ω, ∫ σ, ∑' p, b p * overlap[N, σ 0, σ 1] ^ p
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (H t ω)) ∂P t)) t := by
  have hs : ∀ {u : ℕ → ℝ}, (∀ p, 0 ≤ u p) → (Summable fun p : ℕ => p * u p) → Summable u :=
    fun h0 h => summable_of_summable_natCast_mul_abs (by simpa only [abs_of_nonneg (h0 _)] using h)
  have hR : ∀ σ τ : Fin N → ℤˣ, overlap[N, σ, τ] ∈ Icc (-1 : ℝ) 1 := fun σ τ =>
    abs_le.1 (abs_inv_mul_units_dotProduct_le_one (by simp) σ τ)
  have key := convexOn_and_hasDerivAt_integral_log_sum_exp_of_covariance
    (Z := fun t σ ω => H t ω σ) (posSemidef_natCast_mul_tsum_overlap ha0 (hs ha0 ha) N)
    (posSemidef_natCast_mul_tsum_overlap hb0 (hs hb0 hb) N) hH hH0 (fun t σ τ => by
      simp only [hHc, Matrix.of_apply]
      rw [mul_left_comm, ← mul_add]
      refine congrArg _ ?_
      rw [← tsum_mul_left, ← (summable_mul_pow_of_mem_Icc (hs ha0 ha).abs (hR σ τ) fun p =>
        p).tsum_add ((summable_mul_pow_of_mem_Icc (hs hb0 hb).abs (hR σ τ) fun p => p).mul_left _)]
      exact tsum_congr fun p => by rw [hc]; ring) 0
  simp only [Pi.zero_apply, add_zero] at key
  refine ⟨key.1.smul (by positivity), fun t => ?_⟩
  convert (key.2 t).const_mul (N : ℝ)⁻¹ using 1
  have := (hH t).isProbabilityMeasure
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have h1 : ∀ σ : Fin N → ℤˣ, overlap[N, σ, σ] = 1 :=
    inv_mul_units_dotProduct_self (by simp) hN'
  simp only [Matrix.of_apply, h1, one_pow, mul_one, ← mul_sub, integral_const_mul]
  rw [mul_left_comm, inv_mul_cancel_left₀ hN']
  refine congrArg (t * ·) ?_
  have hin : ∀ ω, ∫ σ, (∑' p, b p - ∑' p, b p * overlap[N, σ 0, σ 1] ^ p)
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun σ => H t ω σ) = ∑' p, b p -
      ∫ σ, ∑' p, b p * overlap[N, σ 0, σ 1] ^ p
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun σ => H t ω σ) := fun ω => by
    rw [integral_sub (integrable_const _) Integrable.of_finite]
    simp
  obtain ⟨M, hM⟩ := Finite.exists_le fun σ : Fin 2 → Fin N → ℤˣ =>
    |∑' p, b p * overlap[N, σ 0, σ 1] ^ p|
  simp only [hin]
  rw [integral_sub (integrable_const _) ((memLp_integral_pi_count_tilted_of_bound 1 (H t)
    (fun σ => ((hH t).eval σ).aemeasurable) (fun _ σ => ∑' p, b p * overlap[N, σ 0, σ 1] ^ p)
    (fun σ => aemeasurable_const) M (ae_of_all _ fun _ => hM)).integrable le_rfl)]
  simp

/-- Gaussian Hamiltonians with the coefficients `c t`, for all `t` and `N`: the coordinates of
centered Gaussian vectors with the covariances `N ∑ₚ c t p R^p`. Their free energies converge to the
Parisi formula. -/
private theorem exists_gaussian_path_tendsto_parisiInfimum :
    ∃ P : ∀ N : ℕ, ℝ → Measure (EuclideanSpace ℝ (Fin N → ℤˣ)),
      (∀ N t, HasGaussianLaw (fun (ω : EuclideanSpace ℝ (Fin N → ℤˣ)) σ => ω σ) (P N t)) ∧
      (∀ N t σ, ∫ ω, ω σ ∂P N t = 0) ∧
      (∀ N t σ τ, ∫ ω, ω σ * ω τ ∂P N t = N * ∑' p, c t p * overlap[N, σ, τ] ^ p) ∧
      ∀ t, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (ω σ)) ∂P N t) atTop
        (𝓝 parisiInfimum[c t]) := by
  have hc0 : ∀ t p, 0 ≤ c t p := fun t p => by
    rw [hc]
    exact add_nonneg (ha0 p) (mul_nonneg (sq_nonneg t) (hb0 p))
  have hcs : ∀ t, Summable fun p : ℕ => p * c t p := fun t =>
    (ha.add (hb.mul_left (t ^ 2))).congr fun p => by rw [hc]; ring
  have hcs' : ∀ t, Summable (c t) := fun t => summable_of_summable_natCast_mul_abs (by
    simpa only [abs_of_nonneg (hc0 t _)] using hcs t)
  obtain ⟨C, hC, hCe⟩ : ∃ C : ∀ N : ℕ, ℝ → Matrix (Fin N → ℤˣ) (Fin N → ℤˣ) ℝ,
      (∀ N t, (C N t).PosSemidef) ∧
      ∀ N t σ τ, C N t σ τ = N * ∑' p, c t p * overlap[N, σ, τ] ^ p :=
    ⟨_, fun N t => posSemidef_natCast_mul_tsum_overlap (hc0 t) (hcs' t) N, fun _ _ _ _ => rfl⟩
  have h1 := fun N t => hasGaussianLaw_ofLp_multivariateGaussian (C N t)
  have h2 := fun N t => integral_eval_multivariateGaussian (C N t)
  have h3 := fun N t σ τ => (integral_mul_eval_multivariateGaussian (hC N t) σ τ).trans
    (hCe N t σ τ)
  refine ⟨fun N t => multivariateGaussian 0 (C N t), h1, h2, h3, fun t => ?_⟩
  exact tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_tsum (hc0 t)
    (by simp [hc, ha00, hb00]) (hcs t) (Ω := fun N => EuclideanSpace ℝ (Fin N → ℤˣ))
    (μ := fun N => multivariateGaussian 0 (C N t)) (H := fun N ω σ => ω σ) (fun N _ => h1 N t)
    (fun N _ => h2 N t) fun N _ => h3 N t

/-- The Parisi formula is a convex function of `t` for the models with the coefficients
`a p + t² b p`, because it is the limit of free energies. This is not obvious from the formula. -/
theorem convexOn_parisiInfimum_coeff : ConvexOn ℝ univ fun t => parisiInfimum[c t] := by
  obtain ⟨P, hP, hP0, hPc, hlim⟩ :=
    exists_gaussian_path_tendsto_parisiInfimum ha0 hb0 ha00 hb00 ha hb hc
  refine isClosed_setOfPred_convexOn.mem_of_tendsto (tendsto_pi_nhds.2 hlim) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (convexOn_and_hasDerivAt_free_energy_coeff ha0 hb0 ha hb hc hN (hP N) (hP0 N)
    (hPc N)).1

/-- **The Parisi formula is differentiable in the parameters of the model** (Panchenko, Theorem
3.7): it is convex, and it is semiconcave. -/
theorem differentiable_parisiInfimum_coeff : Differentiable ℝ fun t => parisiInfimum[c t] :=
  fun t => by
    have h := concaveOn_parisiInfimum_coeff_sub ha0 hb0 ha00 hb00 ha hb hc (|t| + 1)
    refine ((convexOn_parisiInfimum_coeff ha0 hb0 ha00 hb00 ha hb hc).subset (subset_univ _)
      (convex_Icc _ _)).differentiableAt_of_concaveOn_sub h (by fun_prop) ?_
    rw [interior_Icc]
    exact abs_lt.1 (lt_add_one _)

/-- **The derivatives of the free energies converge to the derivative of the Parisi formula**
(Panchenko, Eqs. (3.96) and (3.98)). The Hamiltonians `H N` have the coefficients
`a p + t² b p` for one value of `t`, and `η(x) = ∑ₚ b p x^p`. -/
theorem tendsto_mul_sub_integral_overlap_deriv_parisiInfimum {t : ℝ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ N, 0 < N → HasGaussianLaw (fun ω σ => H N ω σ) (μ N))
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂μ N = 0)
    (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂μ N =
      N * ∑' p, c t p * overlap[N, σ, τ] ^ p) :
    Tendsto (fun N : ℕ => t * (∑' p, b p - ∫ ω, ∫ σ, ∑' p, b p * overlap[N, σ 0, σ 1] ^ p
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (H N ω)) ∂μ N)) atTop
      (𝓝 (deriv (fun t => parisiInfimum[c t]) t)) := by
  obtain ⟨P, hP, hP0, hPc, hlim⟩ :=
    exists_gaussian_path_tendsto_parisiInfimum ha0 hb0 ha00 hb00 ha hb hc
  have key := fun (N : ℕ) (hN : 0 < N) => convexOn_and_hasDerivAt_free_energy_coeff ha0 hb0
    ha hb hc hN (hP N) (hP0 N) (hPc N)
  refine tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo (a := t - 1) (b := t + 1)
    (f := fun (N : ℕ) t => (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (ω σ)) ∂P N t)
    ⟨by linarith, by linarith⟩ ?_ ?_ (fun s _ => hlim s)
    (differentiable_parisiInfimum_coeff ha0 hb0 ha00 hb00 ha hb hc t)
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact (key N hN).1.subset (subset_univ _) (convex_Ioo _ _)
  · filter_upwards [eventually_gt_atTop 0] with N hN
    convert (key N hN).2 t using 3
    have h1 := integral_pi_count_tilted_eq_of_covariance (hP N t) (hH N hN) (hP0 N t) (hH0 N hN)
      (fun σ τ => by rw [hHc N hN, hPc]) 0
      fun σ : Fin 2 → Fin N → ℤˣ => ∑' p, b p * overlap[N, σ 0, σ 1] ^ p
    simpa only [Pi.zero_apply, add_zero] using h1

/-- **The derivative of the Parisi formula and the limits of the overlap** (Panchenko, Theorem 3.7,
Eq. (3.89)). Let `m` be a limit, along some filter, of the laws of the overlap of two replicas of
the model with the coefficients `a p + t² b p`. Then the derivative of the Parisi formula in `t` is
`t (η(1) - ∫ η dm)`, where `η(x) = ∑ₚ b p x^p`. -/
theorem deriv_parisiInfimum_coeff_eq {t : ℝ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ N, 0 < N → HasGaussianLaw (fun ω σ => H N ω σ) (μ N))
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂μ N = 0)
    (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂μ N =
      N * ∑' p, c t p * overlap[N, σ, τ] ^ p) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {m : Measure ℝ} [IsProbabilityMeasure m] (hm : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun N => ∫ ω, ∫ σ, f overlap[N, σ 0, σ 1]
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (H N ω)) ∂μ N) l (𝓝 (∫ x, f x ∂m))) :
    deriv (fun t => parisiInfimum[c t]) t = t * (∑' p, b p - ∫ x, ∑' p, b p * x ^ p ∂m) := by
  have hR : ∀ {N : ℕ} (σ τ : Fin N → ℤˣ), overlap[N, σ, τ] ∈ Icc (-1 : ℝ) 1 := fun σ τ =>
    abs_le.1 (abs_inv_mul_units_dotProduct_le_one (by simp) σ τ)
  -- the limit law is supported on `[-1, 1]`
  have hm1 : ∀ᵐ x ∂m, x ∈ Icc (-1 : ℝ) 1 := by
    let g : BoundedContinuousFunction ℝ ℝ := .ofNormedAddCommGroup
      (fun x => min 1 (max 0 (|x| - 1))) (by fun_prop) 1 fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact min_le_left _ _
    have hg : ∀ x, 0 ≤ g x := fun x => le_min zero_le_one (le_max_left _ _)
    have hg0 : ∀ x, g x = 0 → x ∈ Icc (-1 : ℝ) 1 := fun x hx => abs_le.1 (by
      by_contra h
      exact (lt_min one_pos (lt_max_of_lt_right (sub_pos.2 (not_le.1 h)))).ne' hx)
    have hgI : ∀ x ∈ Icc (-1 : ℝ) 1, g x = 0 := fun x hx => by
      simp [g, max_eq_left (sub_nonpos.2 (abs_le.2 hx))]
    have h := hm g
    simp only [hgI _ (hR _ _), integral_zero] at h
    filter_upwards [(integral_eq_zero_iff_of_nonneg hg (g.integrable m)).1
      (tendsto_nhds_unique h tendsto_const_nhds)] with x hx using hg0 x hx
  have hbs : Summable b := summable_of_summable_natCast_mul_abs (by
    simpa only [abs_of_nonneg (hb0 _)] using hb)
  -- `η` after the projection to `[-1, 1]` is bounded and continuous
  let η : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun x => ∑' p, b p * (x : ℝ) ^ p,
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_tsum_mul_pow hbs.abs fun p => p)⟩
  let f : BoundedContinuousFunction ℝ ℝ := (BoundedContinuousFunction.mkOfCompact η).compContinuous
    ⟨projIcc (-1) 1 (by norm_num), continuous_projIcc⟩
  have hf : ∀ x ∈ Icc (-1 : ℝ) 1, f x = ∑' p, b p * x ^ p := fun x hx =>
    congrArg η (projIcc_of_mem (by norm_num) hx)
  have h1 := (tendsto_mul_sub_integral_overlap_deriv_parisiInfimum ha0 hb0 ha00 hb00 ha hb hc hH hH0
    hHc).mono_left hl
  have h2 := ((hm f).const_sub (∑' p, b p)).const_mul t
  simp only [hf _ (hR _ _), integral_congr_ae (hm1.mono hf)] at h2
  exact tendsto_nhds_unique h1 h2

end Coefficients

/-- **Theorem 3.7 of Panchenko.**  Let the Hamiltonians `H N` be centered and Gaussian with the
covariance `N ∑ₚ β_p² R^p`, and let `m` be a limit of the laws of the overlap `R₁₂` along some
filter. Then, for every `p ≥ 1`, the Parisi formula is differentiable in the parameter `β_p`, and its
derivative is `β_p (1 - ∫ x^p dm)`. -/
theorem hasDerivAt_parisiInfimum_update {β : ℕ → ℝ} (hβ0 : β 0 = 0)
    (hβ : Summable fun p : ℕ => p * β p ^ 2) {p : ℕ} (hp : p ≠ 0) {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ N, 0 < N → HasGaussianLaw (fun ω σ => H N ω σ) (μ N))
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂μ N = 0)
    (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂μ N =
      N * ∑' p, β p ^ 2 * overlap[N, σ, τ] ^ p) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {m : Measure ℝ} [IsProbabilityMeasure m] (hm : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun N => ∫ ω, ∫ σ, f overlap[N, σ 0, σ 1]
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (H N ω)) ∂μ N) l (𝓝 (∫ x, f x ∂m))) :
    HasDerivAt (fun t => parisiInfimum (fun x => ∑' q : ℕ, q * Function.update β p t q ^ 2 *
        x ^ (q - 1)) fun x => x * (∑' q : ℕ, q * Function.update β p t q ^ 2 * x ^ (q - 1)) -
          ∑' q, Function.update β p t q ^ 2 * x ^ q)
      (β p * (1 - ∫ x, x ^ p ∂m)) (β p) := by
  have ha0 : ∀ q, 0 ≤ Function.update β p 0 q ^ 2 := fun q => sq_nonneg _
  have hb0 : ∀ q, 0 ≤ (Pi.single p 1 : ℕ → ℝ) q := fun q => by
    rw [Pi.single_apply]
    positivity
  have ha : Summable fun q : ℕ => (q : ℝ) * Function.update β p 0 q ^ 2 :=
    .of_nonneg_of_le (fun q => mul_nonneg q.cast_nonneg (ha0 q)) (fun q => by
      rcases eq_or_ne q p with rfl | hq
      · rw [Function.update_self, sq, mul_zero, mul_zero]
        positivity
      · rw [Function.update_of_ne hq]) hβ
  have hb : Summable fun q : ℕ => (q : ℝ) * (Pi.single p 1 : ℕ → ℝ) q :=
    summable_of_ne_finset_zero (s := {p}) fun q hq => by
      rw [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hq), mul_zero]
  have hc : ∀ (t : ℝ) q, Function.update β p t q ^ 2 =
      Function.update β p 0 q ^ 2 + t ^ 2 * (Pi.single p 1 : ℕ → ℝ) q := fun t q => by
    rcases eq_or_ne q p with rfl | hq
    · simp
    · simp [hq]
  have hsum : ∀ x : ℝ, ∑' q, (Pi.single p 1 : ℕ → ℝ) q * x ^ q = x ^ p := fun x => by
    rw [tsum_eq_single p fun q hq => by rw [Pi.single_eq_of_ne hq, zero_mul], Pi.single_eq_same,
      one_mul]
  have h00 : Function.update β p 0 0 ^ 2 = 0 := by
    rw [Function.update_of_ne hp.symm, hβ0, sq, mul_zero]
  have h00' : (Pi.single p 1 : ℕ → ℝ) 0 = 0 := Pi.single_eq_of_ne hp.symm _
  have h1 := (differentiable_parisiInfimum_coeff ha0 hb0 h00 h00' ha hb hc (β p)).hasDerivAt
  rwa [deriv_parisiInfimum_coeff_eq ha0 hb0 h00 h00' ha hb hc hH hH0
    (by simpa only [Function.update_eq_self] using hHc) hl hm, tsum_pi_single,
    integral_congr_ae (ae_of_all _ hsum)] at h1

end SpinGlasses
