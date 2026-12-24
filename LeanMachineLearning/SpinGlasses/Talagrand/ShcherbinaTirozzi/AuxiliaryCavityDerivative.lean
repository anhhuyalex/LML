/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.ExpIteratedDeriv
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivDiv
import LeanMachineLearning.ForMathlib.Data.Matrix.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.SmoothingDerivatives
import LeanMachineLearning.ForMathlib.Probability.WeightedFieldCoefficients

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaGaussianSplit
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedSteinBound
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityDerivative

/-!
# The Shcherbina--Tirozzi model: the derivative along the auxiliary cavity path

For a system on `ℝ^(N+1)` with `M` old constraints and one isolated constraint, the auxiliary path
replaces the isolated field `S_{t}(σ)` by `S_v = √v S_t(σ) + √(1 - v) (√q z + √(ρ - q) ξ)`
(Talagrand, *Spin Glasses*, Vol. I, Eqs. (3.89)--(3.90)). The shared Gaussians are the row
`g_M = w ∘ Sum.inl` of the isolated constraint and `z = w (Sum.inr ())`; each replica carries its
own `ξ`.

This file proves Lemma 3.2.8: the derivative in `v` of
`ν_{t,v} (f(σ) ∏_r ψ_r (S_v^r))` is bounded by the averages of `|f|` times the deviations of the
overlaps `(N + 1)⁻¹ (∑_{i < N} σᵃ_i σᵇ_i + t σᵃ_N σᵇ_N)` from `ρ` (if `a = b`) or `q`
(if `a ≠ b`). The overlap carries the factor `t` on the last spin, which is what the covariance
of the field is; Eq. (3.96) is printed with the full overlap and an error `ν (|f|) / N`.

## Main declarations

* `SpinGlasses.exists_hasDerivAt_shcherbinaTirozziAuxCavity_abs_le`: Lemma 3.2.8.
* `SpinGlasses.continuousOn_shcherbinaTirozziAuxCavity`: continuity of `v ↦ ν_{t,v}(f ∏ ψ_r)` on
  `[0, 1]`.
* `SpinGlasses.integrable_shcherbinaTirozziAuxCavity_shared`: integrability in `(d, w)` of the
  quenched replica average, used to relate `(d, w)` to `(d_full, z)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal Topology Matrix

namespace SpinGlasses

local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

universe u

variable {N M : ℕ} {R : Type u} [Fintype R]

/-- The auxiliary field as `√v (X x ⬝ᵥ w) + √(1 - v) (Y ⬝ᵥ w + √(ρ - q) ξ)`: the coefficient
vectors `X x`, `Y` of the shared Gaussians, their covariances, and the growth of `X`. -/
theorem exists_auxCavity_field_coefficients (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (q : ℝ) :
    ∃ (X : ℝ^(N + 1) → Fin (N + 1) ⊕ Unit → ℝ) (Y : Fin (N + 1) ⊕ Unit → ℝ),
      (∀ x w, X x ⬝ᵥ w = (Real.sqrt (N + 1))⁻¹ *
          ((∑ i : Fin N, w (Sum.inl i.castSucc) * x i.castSucc) +
            Real.sqrt t * (w (Sum.inl (Fin.last N)) * x (Fin.last N)))) ∧
      (∀ w, Y ⬝ᵥ w = Real.sqrt q * w (Sum.inr ())) ∧ (∀ x, X x ⬝ᵥ Y = 0) ∧
      Y ⬝ᵥ Y = Real.sqrt q * Real.sqrt q ∧
      (∀ x y, X x ⬝ᵥ X y = ((N : ℝ) + 1)⁻¹ *
        ((∑ i : Fin N, x i.castSucc * y i.castSucc) +
          t * (x (Fin.last N) * y (Fin.last N)))) ∧
      (∀ k, Measurable fun x => X x k) ∧ (∀ k x, |X x k| ≤ 1 * (1 + ‖x‖) ^ 1) ∧
      X = (fun x => Sum.elim
        (fun i => (Real.sqrt (N + 1))⁻¹ * ((if i = Fin.last N then Real.sqrt t else 1) * x i))
        (0 : Unit → ℝ)) ∧ Y = Sum.elim (0 : Fin (N + 1) → ℝ) (fun _ : Unit => Real.sqrt q) := by
  have hcast : ∀ i : Fin N, (i.castSucc : Fin (N + 1)) ≠ Fin.last N := fun i =>
    (Fin.castSucc_lt_last i).ne
  have hsN : |(Real.sqrt (N + 1))⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (le_add_of_nonneg_left (Nat.cast_nonneg N)))
  have hs (i : Fin (N + 1)) :
      |(Real.sqrt (N + 1))⁻¹ * (if i = Fin.last N then Real.sqrt t else 1)| ≤ 1 := by
    have h1 : |if i = Fin.last N then Real.sqrt t else 1| ≤ 1 := by
      split
      · rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 ht1
      · simp
    exact (abs_mul_le_mul_of_abs_le hsN h1).trans_eq (one_mul 1)
  obtain ⟨X, Y, hX, hY, horth, hYY, hXX, hXm, hXb, hX_eq, hY_eq⟩ :=
    exists_weighted_field_coefficients
      (fun i : Fin (N + 1) => (Real.sqrt (N + 1))⁻¹ * if i = Fin.last N then Real.sqrt t else 1)
      zero_le_one hs (Real.sqrt q)
  refine ⟨X, Y, fun x w => ?_, hY, horth, hYY, fun x y => ?_, hXm,
    fun k x => by simpa only [pow_one] using hXb k x, ?_, hY_eq⟩
  · rw [hX, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
    simp only [hcast, reduceIte, mul_one]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  · have hs2 : (Real.sqrt (N + 1))⁻¹ ^ 2 = ((N : ℝ) + 1)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]
    have ht : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
    rw [hXX, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
    simp only [hcast, reduceIte, mul_one, mul_pow, hs2, ht]
    ring
  · rw [hX_eq]
    simp only [mul_assoc]

/-- The coefficient vectors at the full-spin endpoint `t = 1`, where the field is the plain
inner product of the spins with the Gaussians. -/
theorem exists_auxCavity_field_coefficients_one (N : ℕ) (q : ℝ) :
    ∃ (X : ℝ^(N + 1) → Fin (N + 1) ⊕ Unit → ℝ) (Y : Fin (N + 1) ⊕ Unit → ℝ),
      (∀ x w, X x ⬝ᵥ w = (Real.sqrt (N + 1))⁻¹ * ∑ i, w (Sum.inl i) * x i) ∧
      (∀ w, Y ⬝ᵥ w = Real.sqrt q * w (Sum.inr ())) ∧
      (∀ x, X x ⬝ᵥ Y = 0) ∧ Y ⬝ᵥ Y = Real.sqrt q * Real.sqrt q ∧
      (∀ x y, X x ⬝ᵥ X y = ((N : ℝ) + 1)⁻¹ * ∑ i, x i * y i) ∧
      (∀ k, Measurable fun x => X x k) ∧ ∀ k x, |X x k| ≤ 1 * (1 + ‖x‖) ^ 1 := by
  obtain ⟨X, Y, hX, hY, horth, hYY, hXX, hXm, hXb, -, -⟩ :=
    exists_auxCavity_field_coefficients N (t := 1) zero_le_one le_rfl q
  refine ⟨X, Y, fun x w => ?_, hY, horth, hYY, fun x y => ?_, hXm, hXb⟩
  · rw [hX]
    simp only [Real.sqrt_one, one_mul, Fin.sum_univ_castSucc
      (fun i : Fin (N + 1) => w (Sum.inl i) * x i)]
  · rw [hXX, Fin.sum_univ_castSucc (fun i => x i * y i), one_mul]

/-- All polynomial moments of the confinement constants of the cavity Hamiltonian are finite
under the old disorder. -/
theorem integrable_cavity_confinement_pow (κ h : ℝ) (r : ℝ≥0) {rBar : ℝ}
    (hrr : rBar ≤ r) (u : Fin M → ℝ → ℝ) {D₁ : ℝ} (hD0 : 0 ≤ D₁) (deg : ℕ) :
    Integrable (fun d : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) =>
        (1 + (|h| * (∑ i, |d.2.2 i|) + |d.1|) +
          (|κ| + (|h| * (∑ i, |d.2.2 i|) + |d.1|) + ((r : ℝ) - rBar) / 2 +
            ∑ k, (|u k 0| + D₁ * ∑ i, |d.2.1 k i|))) ^ deg)
      ((gaussianReal 0 r).prod
        ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))) := by
  have hpos : ∀ d : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)),
      0 ≤ 1 + (|h| * (∑ i, |d.2.2 i|) + |d.1|) +
        (|κ| + (|h| * (∑ i, |d.2.2 i|) + |d.1|) + ((r : ℝ) - rBar) / 2 +
          ∑ k, (|u k 0| + D₁ * ∑ i, |d.2.1 k i|)) := fun d => by
    have h1 : 0 ≤ ∑ i, |d.2.2 i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ k, (|u k 0| + D₁ * ∑ i, |d.2.1 k i|) := Finset.sum_nonneg fun k _ =>
      add_nonneg (abs_nonneg _) (mul_nonneg hD0 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    have h3 : 0 ≤ |h| * (∑ i, |d.2.2 i|) + |d.1| :=
      add_nonneg (mul_nonneg (abs_nonneg _) h1) (abs_nonneg _)
    linarith [abs_nonneg κ]
  set A : ℝ := 1 + |κ| + (2 * |h| + 2) + ((r : ℝ) - rBar) / 2 + ((∑ k, |u k 0|) + D₁)
  refine integrable_of_abs_le_cavity_disorder_pow r (by fun_prop) (K := A ^ deg) (d := deg)
    fun d => ?_
  rw [abs_of_nonneg (pow_nonneg (hpos d) _), ← mul_pow]
  exact pow_le_pow_left₀ (hpos d) (one_add_cavity_confinement_le κ h hrr u hD0 d) deg

/-- **Talagrand, Lemma 3.2.8**: along the auxiliary cavity path, for any factors `ψ r` with two
bounded derivatives (for instance `1`, `u'`, `u'' + u'²`) and any observable `f` of the spins of
polynomial growth, `v ↦ ν_{t,v} (f ∏_r ψ_r (S_v^r))` is differentiable on `(0, 1)` and its
derivative is at most `(n + 1)² B ^ (n + 2)` times
`∑_{a, b} ν_{t,v} (|f| |R^t_{a,b} - (ρ if a = b, else q)|)`, where `n = |R|`, the replicas `a, b`
run over `R` and two fresh ones, and `B` is `1` plus the sum of the bounds on `ψ`, `ψ'`, `ψ''`,
`u'`, `u''`. The constant does not depend on `N`, `M`, `κ`, `h` or `t`. -/
theorem exists_hasDerivAt_shcherbinaTirozziAuxCavity_abs_le [DecidableEq R] {κ h : ℝ}
    (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {q ρ : ℝ} (hq : 0 ≤ q) (hqρ : q ≤ ρ) {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu₂ : Differentiable ℝ (deriv u)) (hu0 : ∀ x, u x ≤ 0) {D₁ D₂ : ℝ}
    (hD₁ : ∀ x, |deriv u x| ≤ D₁) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    (hψ₂d : ∀ r, Differentiable ℝ (deriv (ψ r))) {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀)
    (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁) (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂)
    {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
    let P := (gaussianReal 0 r).prod
      ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
    let γ := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
    let S (v : ℝ) (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) : ℝ :=
      Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ *
          ((∑ i : Fin N, w (Sum.inl i.castSucc) * p.1 i.castSucc) +
            Real.sqrt t * (w (Sum.inl (Fin.last N)) * p.1 (Fin.last N)))) +
        Real.sqrt (1 - v) * (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
    let G (v : ℝ) (d : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)))
        (w : Fin (N + 1) ⊕ Unit → ℝ) : Measure (ℝ^(N + 1) × ℝ) :=
      ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun p =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 p.1 +
          u (S v w p)
    let T (a b : Option (Option R)) : ℝ :=
      ∫ d, ∫ w, ∫ σ : Option (Option R) → ℝ^(N + 1) × ℝ,
        |f (fun l => (σ (some (some l))).1)| *
          |((N : ℝ) + 1)⁻¹ * ((∑ i : Fin N, (σ a).1 i.castSucc * (σ b).1 i.castSucc) +
              t * ((σ a).1 (Fin.last N) * (σ b).1 (Fin.last N))) - if a = b then ρ else q|
        ∂(Measure.pi fun _ : Option (Option R) => G v₀ d w) ∂γ ∂P
    ∃ D : ℝ, HasDerivAt
        (fun v => ∫ d, ∫ w, ∫ σ : R → ℝ^(N + 1) × ℝ,
          f (fun l => (σ l).1) * ∏ l, ψ l (S v w (σ l))
          ∂(Measure.pi fun _ : R => G v d w) ∂γ ∂P) D v₀ ∧
      |D| ≤ ((Fintype.card R : ℝ) + 1) ^ 2 *
        (1 + |M₀| + |M₁| + |M₂| + |D₁| + |D₂|) ^ (Fintype.card R + 2) * ∑ a, ∑ b, T a b := by
  intro P γ S G T
  have hum : Measurable u := hu.continuous.measurable
  have hD0 : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ 0)
  -- the field as a linear form in the shared Gaussians
  obtain ⟨X, Y, hXdot, hYdot, horth, hYY, hXX, hXm, hXb, -, -⟩ :=
    exists_auxCavity_field_coefficients N ht0 ht1 q
  have hB0 : ∀ d : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)),
      0 ≤ |h| * (∑ i, |d.2.2 i|) + |d.1| := fun d =>
    add_nonneg (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (abs_nonneg _)
  have hS : ∀ (v : ℝ) (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ), S v w p =
      Real.sqrt v * (X p.1 ⬝ᵥ w) +
        Real.sqrt (1 - v) * (Y ⬝ᵥ w + Real.sqrt (ρ - q) * p.2) := fun v w p => by
    rw [hXdot, hYdot]
  have hcov : ∀ (a b : Option (Option R)) (x y : ℝ^(N + 1)),
      X x ⬝ᵥ X y - (Y ⬝ᵥ Y + if a = b then Real.sqrt (ρ - q) ^ 2 else 0) =
        ((N : ℝ) + 1)⁻¹ * ((∑ i : Fin N, x i.castSucc * y i.castSucc) +
          t * (x (Fin.last N) * y (Fin.last N))) - if a = b then ρ else q := fun a b x y => by
    rw [hXX, hYY, Real.mul_self_sqrt hq, Real.sq_sqrt (sub_nonneg.2 hqρ)]
    split <;> ring
  have hmain := exists_hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_abs_le
    (volume : Measure (ℝ^(N + 1))) P hκ hB0
    (integrable_cavity_confinement_pow κ h r hrr (fun _ => u) hD0)
    (measurable_cavity_exponent (fun _ => hum) t)
    (fun d σ =>
      neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr ht0 ht1 (fun _ => hu0) d.2.1 d.2.2 σ)
    (fun d _ hσ =>
      le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one κ h d.1 hrr ht0 ht1 (fun _ => hu)
      (fun _ => hD₁) d.2.1 d.2.2 hσ)
    X Y hXm hXb horth (Real.sqrt (ρ - q)) hu hu₂ hu0 hD₁ hD₂ ψ hψd hψ₂d hM₀ hM₁ hM₂ hf hfb hv₀
  simp only [← hS, hcov] at hmain
  exact hmain

/-- **Continuity of `v ↦ ν_{t,v}(f ∏_l ψ_l(S_v^l))` on `[0, 1]`** in the `(d, w)` representation of
`exists_hasDerivAt_shcherbinaTirozziAuxCavity_abs_le`. -/
theorem continuousOn_shcherbinaTirozziAuxCavity {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ}
    (hrr : rBar ≤ r) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (q ρ : ℝ) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0) {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (ψ : R → ℝ → ℝ) (hψc : ∀ r, Continuous (ψ r)) {M₀ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀)
    {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) :
    let P := (gaussianReal 0 r).prod
      ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
    let γ := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
    let S (v : ℝ) (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) : ℝ :=
      Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ *
          ((∑ i : Fin N, w (Sum.inl i.castSucc) * p.1 i.castSucc) +
            Real.sqrt t * (w (Sum.inl (Fin.last N)) * p.1 (Fin.last N)))) +
        Real.sqrt (1 - v) * (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
    let G (v : ℝ) (d : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)))
        (w : Fin (N + 1) ⊕ Unit → ℝ) : Measure (ℝ^(N + 1) × ℝ) :=
      ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun p =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 p.1 +
          u (S v w p)
    ContinuousOn
      (fun v => ∫ d, ∫ w, ∫ σ : R → ℝ^(N + 1) × ℝ,
        f (fun l => (σ l).1) * ∏ l, ψ l (S v w (σ l))
        ∂(Measure.pi fun _ : R => G v d w) ∂γ ∂P)
      (Icc 0 1) := by
  intro P γ S G
  have hum : Measurable u := hu.continuous.measurable
  have hD0 : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ 0)
  obtain ⟨X, Y, hXdot, hYdot, -, -, -, hXm, hXb, -, -⟩ :=
    exists_auxCavity_field_coefficients N ht0 ht1 q
  have hB0 : ∀ d : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)),
      0 ≤ |h| * (∑ i, |d.2.2 i|) + |d.1| := fun d =>
    add_nonneg (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (abs_nonneg _)
  have hS : ∀ (v : ℝ) (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ), S v w p =
      Real.sqrt v * (X p.1 ⬝ᵥ w) +
        Real.sqrt (1 - v) * (Y ⬝ᵥ w + Real.sqrt (ρ - q) * p.2) := fun v w p => by
    rw [hXdot, hYdot]
  have hmain := continuousOn_integral_integral_pi_tilted_prod_gaussianReal_sqrt
    (volume : Measure (ℝ^(N + 1))) P hκ hB0
    (integrable_cavity_confinement_pow κ h r hrr (fun _ => u) hD0)
    (measurable_cavity_exponent (fun _ => hum) t)
    (fun d σ =>
      neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr ht0 ht1 (fun _ => hu0) d.2.1 d.2.2 σ)
    (fun d _ hσ =>
      le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one κ h d.1 hrr ht0 ht1 (fun _ => hu)
      (fun _ => hD₁) d.2.1 d.2.2 hσ)
    X Y hXm hXb (Real.sqrt (ρ - q)) hu hu0 hD₁ ψ hψc hM₀ hf hfb
  simp only [← hS] at hmain
  exact hmain

/-- **Integrability on `P.prod γ` of the quenched replica average** in `(d, w)` for `v ∈ [0, 1]`,
used for Fubini when relating `(d, w)` to `(d_full, z)`. -/
theorem integrable_shcherbinaTirozziAuxCavity_shared {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0)
    {rBar : ℝ} (hrr : rBar ≤ r) {t v : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (q ρ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0) {D₁ : ℝ}
    (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    {G_obs : (Fin (N + 1) ⊕ Unit → ℝ) → (R → ℝ^(N + 1) × ℝ) → ℝ}
    (hGm : Measurable fun p : (Fin (N + 1) ⊕ Unit → ℝ) × (R → ℝ^(N + 1) × ℝ) => G_obs p.1 p.2)
    {C_G : ℝ} {m : ℕ} (hGb : ∀ w σ, |G_obs w σ| ≤ C_G * ∏ l, (1 + ‖σ l‖) ^ m) :
    let P := (gaussianReal 0 r).prod
      ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
    let γ := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
    let S (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) : ℝ :=
      Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ *
          ((∑ i : Fin N, w (Sum.inl i.castSucc) * p.1 i.castSucc) +
            Real.sqrt t * (w (Sum.inl (Fin.last N)) * p.1 (Fin.last N)))) +
        Real.sqrt (1 - v) * (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
    Integrable
      (fun p : (ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) ×
          (Fin (N + 1) ⊕ Unit → ℝ) =>
        ∫ σ : R → ℝ^(N + 1) × ℝ, G_obs p.2 σ
          ∂(Measure.pi fun _ : R =>
            ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun q₀ =>
              -shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1.1 (fun _ => u) p.1.2.1 p.1.2.2
                q₀.1 +
                u (S p.2 q₀)))
      (P.prod γ) := by
  intro P γ S
  have hum : Measurable u := hu.continuous.measurable
  have hD0 : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ 0)
  obtain ⟨X, Y, hXdot, hYdot, -, -, -, hXm, hXb, -, -⟩ :=
    exists_auxCavity_field_coefficients N ht0 ht1 q
  have hS : ∀ w p, S w p =
      Real.sqrt v * (X p.1 ⬝ᵥ w) +
        Real.sqrt (1 - v) * (Y ⬝ᵥ w + Real.sqrt (ρ - q) * p.2) := fun w p => by
    rw [hXdot, hYdot]
  have hB0 : ∀ d : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)),
      0 ≤ |h| * (∑ i, |d.2.2 i|) + |d.1| := fun d =>
    add_nonneg (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (abs_nonneg _)
  have hmain := integrable_prod_pi_tilted_prod_gaussianReal_sqrt (ι := R)
    (volume : Measure (ℝ^(N + 1))) P hκ hB0
    (integrable_cavity_confinement_pow κ h r hrr (fun _ => u) hD0)
    (measurable_cavity_exponent (fun _ => hum) t)
    (fun d σ =>
      neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr ht0 ht1 (fun _ => hu0) d.2.1 d.2.2 σ)
    (fun d _ hσ =>
      le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one κ h d.1 hrr ht0 ht1 (fun _ => hu)
      (fun _ => hD₁) d.2.1 d.2.2 hσ)
    X Y hXm hXb (Real.sqrt (ρ - q)) hu hu0 hD₁ hv0 hv1 hGm hGb
  simp only [← hS] at hmain
  exact hmain

/-- The explicit coefficients of the split path are orthogonal, measurable and have linear
coordinate growth. Their diagonal and off-diagonal covariance differences equal the original
ones multiplied by the time scale `A`. -/
theorem auxCavity_split_field_coefficients (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {q ρ A : ℝ} (hq : 0 ≤ q) (hqρ : q ≤ ρ) (hA₀ : 0 ≤ A) (hA₁ : A ≤ 1) :
    let X (x : ℝ^(N + 1)) (i : Fin (N + 1)) :=
      (Real.sqrt (N + 1))⁻¹ * ((if i = Fin.last N then Real.sqrt t else 1) * x i)
    let s := Real.sqrt (1 - A) * Real.sqrt q
    let X' (x : ℝ^(N + 1)) : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ :=
      Sum.elim (Real.sqrt A • Sum.elim (X x) (0 : Unit → ℝ)) ![s, 0]
    let Y' : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ :=
      Sum.elim (Real.sqrt A • Sum.elim (0 : Fin (N + 1) → ℝ) (fun _ => Real.sqrt q)) ![0, s]
    (∀ x, X' x ⬝ᵥ Y' = 0) ∧
      (∀ x y (p : Prop) [Decidable p],
        X' x ⬝ᵥ X' y - (Y' ⬝ᵥ Y' + if p then Real.sqrt (A * (ρ - q)) ^ 2 else 0) =
          A * (((N : ℝ) + 1)⁻¹ * ((∑ i : Fin N, x i.castSucc * y i.castSucc) +
            t * (x (Fin.last N) * y (Fin.last N))) - if p then ρ else q)) ∧
      (∀ k, Measurable fun x => X' x k) ∧
      ∀ k x, |X' x k| ≤ (1 + Real.sqrt q) * (1 + ‖x‖) ^ 1 := by
  intro X s X' Y'
  obtain ⟨X₀, Y₀, -, -, horth, hYY, hXX, hXm, hXb, rfl, rfl⟩ :=
    exists_auxCavity_field_coefficients N ht0 ht1 q
  have h (x y : ℝ^(N + 1)) := dotProduct_sub_dotProduct_sumElim_smul (Real.sqrt A) s
    (Sum.elim (X x) (0 : Unit → ℝ)) (Sum.elim (X y) (0 : Unit → ℝ))
    (Sum.elim (0 : Fin (N + 1) → ℝ) (fun _ => Real.sqrt q))
  refine ⟨fun x => ?_, fun x y p _ => ?_, ?_, ?_⟩
  · rw [(h x x).2, horth x, mul_zero]
  · rw [← sub_sub, (h x y).1, Real.sq_sqrt hA₀, hXX x y, hYY, Real.mul_self_sqrt hq,
      Real.sq_sqrt (mul_nonneg hA₀ (sub_nonneg.2 hqρ))]
    split <;> ring
  · rintro (k | j)
    · exact (hXm k).const_mul _
    · exact measurable_const
  · intro k x
    have hq' := Real.sqrt_nonneg q
    have hx := norm_nonneg x
    have hA : Real.sqrt A ≤ 1 := Real.sqrt_le_one.2 hA₁
    rcases k with i | j
    · simp only [X', Sum.elim_inl, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg A)]
      refine (mul_le_of_le_one_left (abs_nonneg _) hA).trans ((hXb i x).trans ?_)
      gcongr
      linarith
    · have hs : |s| ≤ Real.sqrt q := by
        rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hq')]
        exact mul_le_of_le_one_left hq' (Real.sqrt_le_one.2 (by linarith))
      have hj : |(![s, 0] : Fin 2 → ℝ) j| ≤ Real.sqrt q := by
        fin_cases j
        · simpa using hs
        · simp
      exact hj.trans (by
        rw [pow_one]
        nlinarith [mul_nonneg hq' hx])

/-- The marked Shcherbina--Tirozzi auxiliary cavity path with a fixed part of the thermal
variance integrated out. Confinement supplies the integrability of the original replica
weight at each fixed realization of the base disorder. -/
theorem integral_integral_pi_shcherbinaTirozziAuxCavity_eq_split
    {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {u : ℝ → ℝ} (hu : Measurable u)
    (hu₀ : ∀ x, u x ≤ 0) {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f)
    {C : ℝ} {m : ℕ} (hfb : ∀ σ, |f σ| ≤ C * ∏ i, (1 + ‖σ i‖) ^ m)
    {g : R → ℝ → ℝ} (hg : ∀ j, Measurable (g j)) {B : ℝ} (hgB : ∀ j y, |g j y| ≤ B)
    {q ρ A w : ℝ} (hqρ : q ≤ ρ) (hA₀ : 0 ≤ A) (hA₁ : A < 1)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    let P := (gaussianReal 0 r).prod
      ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
    let γ := gaussianReal 0 1
    let ν := (volume : Measure (ℝ^(N + 1))).prod γ
    let E (d : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) (x : ℝ^(N + 1)) :=
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 x
    let b := Real.sqrt ((1 - A) * (ρ - q))
    let W (y : ℝ) := ∫ z, Real.exp (u (y + b * z)) ∂γ
    let G (j : R) (y : ℝ) := (∫ z, g j (y + b * z) * Real.exp (u (y + b * z)) ∂γ) / W y
    let s := Real.sqrt (1 - A) * Real.sqrt q
    let X (x : ℝ^(N + 1)) (i : Fin (N + 1)) :=
      (Real.sqrt (N + 1))⁻¹ * ((if i = Fin.last N then Real.sqrt t else 1) * x i)
    let X' (x : ℝ^(N + 1)) : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ :=
      Sum.elim (Real.sqrt A • Sum.elim (X x) (0 : Unit → ℝ)) ![s, 0]
    let Y' : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ :=
      Sum.elim (Real.sqrt A • Sum.elim (0 : Fin (N + 1) → ℝ) (fun _ => Real.sqrt q)) ![0, s]
    let S (ω : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :=
      Real.sqrt (A * w) * ((Real.sqrt (N + 1))⁻¹ *
        ((∑ i : Fin N, ω (Sum.inl i.castSucc) * p.1 i.castSucc) +
          Real.sqrt t * (ω (Sum.inl (Fin.last N)) * p.1 (Fin.last N)))) +
        Real.sqrt (1 - A * w) * (Real.sqrt q * ω (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
    let S' (ω : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ) (p : ℝ^(N + 1) × ℝ) :=
      Real.sqrt w * (X' p.1 ⬝ᵥ ω) +
        Real.sqrt (1 - w) * (Y' ⬝ᵥ ω + Real.sqrt (A * (ρ - q)) * p.2)
    (∫ d, ∫ ω, ∫ σ : R → ℝ^(N + 1) × ℝ, f (fun j => (σ j).1) * ∏ j, g j (S ω (σ j))
      ∂(Measure.pi fun _ : R => ν.tilted fun p => E d p.1 + u (S ω p))
      ∂(Measure.pi fun _ : Fin (N + 1) ⊕ Unit => γ) ∂P) =
    ∫ d, ∫ ω, ∫ σ : R → ℝ^(N + 1) × ℝ, f (fun j => (σ j).1) * ∏ j, G j (S' ω (σ j))
      ∂(Measure.pi fun _ : R => ν.tilted fun p => E d p.1 + Real.log (W (S' ω p)))
      ∂(Measure.pi fun _ : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 => γ) ∂P := by
  intro P γ ν E b W G s X X' Y' S S'
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  have hEm : Measurable (E d) :=
    Measurable.of_uncurry_left (measurable_cavity_exponent (fun _ => hu) t)
  have hconf (x : ℝ^(N + 1)) : E d x ≤
      0 + (|h| * (∑ i, |d.2.2 i|) + |d.1|) * ‖x‖ - κ * ‖x‖ ^ 2 := by
    simpa only [zero_add] using neg_shcherbinaTirozziCavityHamiltonian_le
      κ h d.1 hrr ht₀ ht₁ (fun _ => hu₀) d.2.1 d.2.2 x
  have hE := integrable_exp_of_confining (μ := volume) hκ hEm.aestronglyMeasurable hconf
  have hfi := integrable_pi_mul_exp_of_confining (μ := volume) hκ hEm.aestronglyMeasurable hconf
    hf.aestronglyMeasurable hfb
  have hfi' : Integrable (fun x : R → ℝ^(N + 1) => (∏ j, Real.exp (E d (x j))) * f x)
      (Measure.pi fun _ : R => volume) := by
    simpa only [Real.exp_sum, mul_comm] using hfi
  obtain ⟨X₀, Y₀, hXdot, -, -, -, -, hXm, -, rfl, rfl⟩ :=
    exists_auxCavity_field_coefficients N ht₀ ht₁ q
  have hX (i : Fin (N + 1)) : Measurable (fun x => X x i) := hXm (Sum.inl i)
  have h := integral_integral_pi_tilted_prod_gaussianReal_sqrt_eq_split hE hEm X hX
    hu hu₀ hf hfi' hg hgB q (sub_nonneg.2 hqρ) hA₀ hA₁ hw₀ hw₁
  let L (ω : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :=
    Real.sqrt (A * w) * (X p.1 ⬝ᵥ fun i => ω (Sum.inl i)) +
      Real.sqrt (1 - A * w) * Real.sqrt q * ω (Sum.inr ()) +
      Real.sqrt (1 - A * w) * Real.sqrt (ρ - q) * p.2
  have hdot (ω : Fin (N + 1) ⊕ Unit → ℝ) (x : ℝ^(N + 1)) :
      X x ⬝ᵥ (fun i => ω (Sum.inl i)) = (Real.sqrt (N + 1))⁻¹ *
        ((∑ i : Fin N, ω (Sum.inl i.castSucc) * x i.castSucc) +
          Real.sqrt t * (ω (Sum.inl (Fin.last N)) * x (Fin.last N))) := by
    change X x ⬝ᵥ (ω ∘ Sum.inl) = _
    simpa only [X, sumElim_dotProduct_sumElim, zero_dotProduct, add_zero,
      Sum.elim_inl, Function.comp_apply] using hXdot x (Sum.elim (ω ∘ Sum.inl) (ω ∘ Sum.inr))
  have hS (ω) (p) : L ω p = S ω p := by
    dsimp only [L, S]
    rw [hdot]
    ring
  change (∫ ω, ∫ σ : R → ℝ^(N + 1) × ℝ, f (fun j => (σ j).1) * ∏ j, g j (L ω (σ j))
      ∂(Measure.pi fun _ : R => ν.tilted fun p => E d p.1 + u (L ω p))
      ∂(Measure.pi fun _ : Fin (N + 1) ⊕ Unit => γ)) = _ at h
  simpa only [hS] using h

/-- Thermal smoothing sends the normalized exponential derivative of each replica's weight to
that of the same order for the smoothed weight. Only the original orders have to be bounded. -/
theorem integral_integral_pi_shcherbinaTirozziAuxCavity_iteratedDeriv_exp_div_eq_split
    {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {u : ℝ → ℝ} (hu : Measurable u)
    (hu₀ : ∀ x, u x ≤ 0) {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f)
    {C : ℝ} {m : ℕ} (hfb : ∀ σ, |f σ| ≤ C * ∏ i, (1 + ‖σ i‖) ^ m)
    {n : ℕ} {D : ℝ} (hud : ∀ j < n, Differentiable ℝ (iteratedDeriv j u))
    (huD : ∀ j, 1 ≤ j → j ≤ n → ∀ y, |iteratedDeriv j u y| ≤ D) (d : R → ℕ)
    (hd : ∀ j, d j ≤ n)
    {q ρ A w : ℝ} (hqρ : q ≤ ρ) (hA₀ : 0 ≤ A) (hA₁ : A < 1)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    let P := (gaussianReal 0 r).prod
      ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
    let γ := gaussianReal 0 1
    let ν := (volume : Measure (ℝ^(N + 1))).prod γ
    let E (ω₀ : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) (x : ℝ^(N + 1)) :=
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t ω₀.1 (fun _ => u) ω₀.2.1 ω₀.2.2 x
    let b := Real.sqrt ((1 - A) * (ρ - q))
    let W (y : ℝ) := ∫ z, Real.exp (u (y + b * z)) ∂γ
    let U (y : ℝ) := Real.exp (u y)
    let s := Real.sqrt (1 - A) * Real.sqrt q
    let X (x : ℝ^(N + 1)) (i : Fin (N + 1)) :=
      (Real.sqrt (N + 1))⁻¹ * ((if i = Fin.last N then Real.sqrt t else 1) * x i)
    let X' (x : ℝ^(N + 1)) : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ :=
      Sum.elim (Real.sqrt A • Sum.elim (X x) (0 : Unit → ℝ)) ![s, 0]
    let Y' : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ :=
      Sum.elim (Real.sqrt A • Sum.elim (0 : Fin (N + 1) → ℝ) (fun _ => Real.sqrt q)) ![0, s]
    let S (ω : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :=
      Real.sqrt (A * w) * ((Real.sqrt (N + 1))⁻¹ *
        ((∑ i : Fin N, ω (Sum.inl i.castSucc) * p.1 i.castSucc) +
          Real.sqrt t * (ω (Sum.inl (Fin.last N)) * p.1 (Fin.last N)))) +
        Real.sqrt (1 - A * w) * (Real.sqrt q * ω (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
    let S' (ω : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ) (p : ℝ^(N + 1) × ℝ) :=
      Real.sqrt w * (X' p.1 ⬝ᵥ ω) +
        Real.sqrt (1 - w) * (Y' ⬝ᵥ ω + Real.sqrt (A * (ρ - q)) * p.2)
    (∫ ω₀, ∫ ω, ∫ σ : R → ℝ^(N + 1) × ℝ, f (fun j => (σ j).1) *
        ∏ j, iteratedDeriv (d j) U (S ω (σ j)) / U (S ω (σ j))
      ∂(Measure.pi fun _ : R => ν.tilted fun p => E ω₀ p.1 + u (S ω p))
      ∂(Measure.pi fun _ : Fin (N + 1) ⊕ Unit => γ) ∂P) =
    ∫ ω₀, ∫ ω, ∫ σ : R → ℝ^(N + 1) × ℝ, f (fun j => (σ j).1) *
        ∏ j, iteratedDeriv (d j) W (S' ω (σ j)) / W (S' ω (σ j))
      ∂(Measure.pi fun _ : R => ν.tilted fun p => E ω₀ p.1 + Real.log (W (S' ω p)))
      ∂(Measure.pi fun _ : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 => γ) ∂P := by
  intro P γ ν E b W U s X X' Y' S S'
  let g (j : R) (y : ℝ) := iteratedDeriv (d j) U y / U y
  have hUm : Measurable U := Real.measurable_exp.comp hu
  have hg (j : R) : Measurable (g j) := (hUm.iteratedDeriv (d j)).div hUm
  obtain ⟨B, -, hB⟩ := exists_abs_iteratedDeriv_exp_comp_le_of_forall_abs_le n D
  have hgB (j : R) (y : ℝ) : |g j y| ≤ B := by
    dsimp only [g, U]
    rw [abs_div, abs_of_pos (Real.exp_pos (u y))]
    exact (div_le_iff₀ (Real.exp_pos (u y))).2 ((hB u hud huD).2 (d j) (hd j) y)
  have h := integral_integral_pi_shcherbinaTirozziAuxCavity_eq_split (M := M) (h := h) hκ r hrr
    ht₀ ht₁ hu hu₀ hf hfb hg hgB hqρ hA₀ hA₁ hw₀ hw₁
  have hmark (j : R) (y : ℝ) :
      (∫ z, g j (y + b * z) * U (y + b * z) ∂γ) / W y = iteratedDeriv (d j) W y / W y :=
    integral_iteratedDeriv_exp_div_mul_exp (μ := γ) hu₀ hud huD (hd j) b y
  change (∫ ω₀, ∫ ω, ∫ σ : R → ℝ^(N + 1) × ℝ,
        f (fun j => (σ j).1) * ∏ j, g j (S ω (σ j))
      ∂(Measure.pi fun _ : R => ν.tilted fun p => E ω₀ p.1 + u (S ω p))
      ∂(Measure.pi fun _ : Fin (N + 1) ⊕ Unit => γ) ∂P) =
      ∫ ω₀, ∫ ω, ∫ σ : R → ℝ^(N + 1) × ℝ, f (fun j => (σ j).1) *
        ∏ j, (∫ z, g j (S' ω (σ j) + b * z) * U (S' ω (σ j) + b * z) ∂γ) / W (S' ω (σ j))
      ∂(Measure.pi fun _ : R => ν.tilted fun p => E ω₀ p.1 + Real.log (W (S' ω p)))
      ∂(Measure.pi fun _ : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 => γ) ∂P at h
  simp_rw [hmark] at h
  exact h

end SpinGlasses
