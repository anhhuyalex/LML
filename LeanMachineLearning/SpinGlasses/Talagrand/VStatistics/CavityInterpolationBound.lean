/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaSegment
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityInterpolationSpeed
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityInterpolationZero
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FunctionalEquation
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityBgNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityInterpolation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative

/-!
# Proposition 5.5.1: the cavity interpolation bound

Talagrand, *Spin Glasses* Vol. I, Section 5.5, Proposition 5.5.1, (5.69)--(5.70), proof
(5.71)--(5.76) assembled.

* `SpinGlasses.exists_abs_integral_cavityBg_interp_sub_le`: (5.76) for a general observable
  `Φ(σ, Y)` of the spins and of the interpolated fields, dominated by a spin observable `|f|`, for
  the interpolating system with a background angle `φ` and a spin law `ρ`: the average at `s = 1`
  is within `Lⁿ α D E⟨f²⟩^{1/2} E⟨(R₁₂ - q)²⟩^{1/2} + K/√(N+1) E⟨f²⟩^{1/2}` of the average at
  `s = 0`; Theorem 5.4.3 for the extended deleted system
  (`exists_integral_integral_sq_empiricalFieldBg_le`) is its only input, no hypothesis;
* `SpinGlasses.exists_abs_integral_cavity_interp_sub_le`: the smart-path case `φ = 0`, `ρ` the
  counting measure;
* `SpinGlasses.exists_abs_sub_integral_cavity_le_of_card`: **Proposition 5.5.1, (5.69)** for any
  finite replica type `ι` of cardinality `n`;
* `SpinGlasses.exists_abs_sub_integral_cavity_pairTriple_le_of_card`: **Proposition 5.5.1,
  (5.70)**, same generality;
* `SpinGlasses.abs_integral_integral_nuBg_sub_le_of_segment`: the segment bound for two field
  energies of the extended cavity system, the analytic step of (5.76);
* `SpinGlasses.sqrt_le_of_speed_sq_bound`, `SpinGlasses.abs_le_of_segment_speed_bound`: the
  arithmetic of the constants (the factor `2 e^{2 n δ}`, the speed bound (5.75) and
  `√(a + b) ≤ √a + √b`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-- `2 n m ≤ (4 m)^n` for `m ≥ 1`: a factor `n` is absorbed in the `n`-th power (used to put the
factor `2 e^{2 n δ} n` of (5.76) into `Lⁿ`). -/
theorem two_mul_natCast_mul_le_pow_four {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (n : ℕ) {m : 𝕜} (hm : 1 ≤ m) : 2 * n * m ≤ (4 * m) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have h1 : (n : 𝕜) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : m ≤ m ^ n := le_self_pow₀ hm hn.ne'
    have h3 : (2 : 𝕜) * 2 ^ n ≤ 4 ^ n := by
      calc (2 : 𝕜) * 2 ^ n = 2 ^ (n + 1) := by ring
        _ ≤ 2 ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4 ^ n := by rw [pow_mul]; norm_num
    calc 2 * (n : 𝕜) * m ≤ 2 * 2 ^ n * m ^ n := by gcongr
      _ = (2 * 2 ^ n) * m ^ n := by ring
      _ ≤ 4 ^ n * m ^ n := by gcongr
      _ = (4 * m) ^ n := by rw [mul_pow]

/-- **The square root of the speed bound (5.75).** If
`S ≤ 2 (n j)² e^{2a} (L₁ a² Q + K₁ / m) + 2 (n (j² D / (2 m)))²` with `0 ≤ j ≤ 3`, `0 ≤ a ≤ 1`
and `m ≥ 1`, then `√S ≤ n (3 e √(2 L₁) a √Q + √(18 e² K₁ + 41 D²) / √m)`. -/
theorem sqrt_le_of_speed_sq_bound {L₁ K₁ D : ℝ} (hL₁ : 0 ≤ L₁) (hK₁ : 0 ≤ K₁) (n : ℕ)
    {j a Q S m : ℝ} (hj0 : 0 ≤ j) (hj : j ≤ 3) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hQ : 0 ≤ Q)
    (hm : 1 ≤ m) (hS : S ≤ 2 * (n * j) ^ 2 * Real.exp (2 * a) * (L₁ * a ^ 2 * Q + K₁ / m) +
      2 * (n * (1 / m / 2 * j ^ 2 * D)) ^ 2) :
    √S ≤ n * (3 * Real.exp 1 * √(2 * L₁) * a * √Q +
      √(18 * Real.exp 1 ^ 2 * K₁ + 41 * D ^ 2) / √m) := by
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hea : Real.exp (2 * a) ≤ Real.exp 1 ^ 2 := by
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith only [ha1])
  have hj2 : j ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ hj0 hj 2
  have h1 : 2 * (n * j) ^ 2 * Real.exp (2 * a) * (L₁ * a ^ 2 * Q + K₁ / m) ≤
      2 * (n ^ 2 * 3 ^ 2) * Real.exp 1 ^ 2 * (L₁ * a ^ 2 * Q + K₁ / m) := by
    rw [mul_pow]
    gcongr
  have h2 : 2 * (n * (1 / m / 2 * j ^ 2 * D)) ^ 2 ≤ 41 * n ^ 2 * D ^ 2 / m := by
    have hm2 : (1 / m) ^ 2 ≤ 1 / m := by
      rw [one_div, sq]
      exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hm)
    calc 2 * (n * (1 / m / 2 * j ^ 2 * D)) ^ 2
        = n ^ 2 * D ^ 2 / 2 * ((j ^ 2) ^ 2 * (1 / m) ^ 2) := by ring
      _ ≤ n ^ 2 * D ^ 2 / 2 * ((3 ^ 2) ^ 2 * (1 / m)) := by gcongr
      _ ≤ n ^ 2 * D ^ 2 / 2 * (82 * (1 / m)) := by gcongr; norm_num
      _ = 41 * n ^ 2 * D ^ 2 / m := by ring
  calc √S ≤ √(n ^ 2 * ((3 * Real.exp 1) ^ 2 * (2 * L₁) * a ^ 2 * Q +
        (18 * Real.exp 1 ^ 2 * K₁ + 41 * D ^ 2) / m)) :=
        Real.sqrt_le_sqrt (hS.trans ((add_le_add h1 h2).trans_eq (by ring)))
    _ = n * √((3 * Real.exp 1) ^ 2 * (2 * L₁) * a ^ 2 * Q +
        (18 * Real.exp 1 ^ 2 * K₁ + 41 * D ^ 2) / m) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg n)]
    _ ≤ n * (√((3 * Real.exp 1) ^ 2 * (2 * L₁) * a ^ 2 * Q) +
        √((18 * Real.exp 1 ^ 2 * K₁ + 41 * D ^ 2) / m)) := by
        gcongr
        exact Real.sqrt_add_le_add_sqrt _ _
    _ = _ := by
        have h3 : √((3 * Real.exp 1) ^ 2 * (2 * L₁) * a ^ 2 * Q) =
            3 * Real.exp 1 * √(2 * L₁) * a * √Q := by
          rw [show (3 * Real.exp 1) ^ 2 * (2 * L₁) * a ^ 2 * Q =
              (3 * Real.exp 1 * a) ^ 2 * (2 * L₁ * Q) by ring, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)]
          ring
        rw [h3, Real.sqrt_div (by positivity)]

/-- **The constants of (5.76).** Let `X` be the error, bounded by `2 e^{2 n δ} √F √S` (the segment
bound), with `δ ≤ 6`, and let the speed second moment satisfy the bound (5.75)
`S ≤ 2 (n j)² e^{2a} (L₁ a² Q + K₁ / m) + 2 (n (j² D / (2 m)))²` with `j ≤ 3`, `a = α D ≤ 1`,
`m = N + 1 ≥ 1`. Then `X ≤ Lⁿ a √F √Q + Kc / √m √F` with `L` depending only on `L₁` and `Kc` on
`n, K₁, D`: take square roots (`√(x + y) ≤ √x + √y`) and absorb `2 n e^{12 n}` in `Lⁿ` by
`two_mul_natCast_mul_le_pow_four`. -/
theorem abs_le_of_segment_speed_bound {L₁ K₁ D : ℝ} (hL₁ : 0 ≤ L₁) (hK₁ : 0 ≤ K₁)
    (n : ℕ) {j a δ Q S X F m : ℝ} (hj0 : 0 ≤ j) (hj : j ≤ 3) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hδ : δ ≤ 6) (hQ : 0 ≤ Q) (hm : 1 ≤ m)
    (hS : S ≤ 2 * (n * j) ^ 2 * Real.exp (2 * a) * (L₁ * a ^ 2 * Q + K₁ / m) +
      2 * (n * (1 / m / 2 * j ^ 2 * D)) ^ 2)
    (hX : X ≤ 2 * Real.exp (2 * n * δ) * √F * √S) :
    X ≤ (Real.exp 12 * (4 * max 1 (3 * Real.exp 1 * √(2 * L₁)))) ^ n * a * √F * √Q +
      (2 * Real.exp (12 * n) * n * √(18 * Real.exp 1 ^ 2 * K₁ + 41 * D ^ 2)) / √m * √F := by
  have hsq := sqrt_le_of_speed_sq_bound hL₁ hK₁ n hj0 hj ha0 ha1 hQ hm hS
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = 3 * Real.exp 1 * √(2 * L₁) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, A₂ = √(18 * Real.exp 1 ^ 2 * K₁ + 41 * D ^ 2) := ⟨_, rfl⟩
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  rw [← hA₁, ← hA₂] at hsq ⊢
  have hexp : Real.exp (2 * n * δ) ≤ Real.exp (12 * n) := Real.exp_le_exp.2 <|
    (mul_le_mul_of_nonneg_left hδ (by positivity)).trans_eq (by ring)
  have hL : 2 * Real.exp (12 * n) * n * A₁ ≤ (Real.exp 12 * (4 * max 1 A₁)) ^ n :=
    calc 2 * Real.exp (12 * n) * n * A₁ = Real.exp (12 * n) * (2 * n * A₁) := by ring
      _ ≤ Real.exp (12 * n) * (2 * n * max 1 A₁) := by
          gcongr
          exact le_max_right _ _
      _ ≤ Real.exp (12 * n) * (4 * max 1 A₁) ^ n := by
          gcongr
          exact two_mul_natCast_mul_le_pow_four n (le_max_left _ _)
      _ = _ := by rw [mul_pow (Real.exp 12), mul_comm (12 : ℝ) (n : ℝ), Real.exp_natCast_mul]
  calc X ≤ 2 * Real.exp (2 * n * δ) * √F * √S := hX
    _ ≤ 2 * Real.exp (12 * n) * √F * (n * (A₁ * a * √Q + A₂ / √m)) := by gcongr
    _ = (2 * Real.exp (12 * n) * n * A₁) * a * √F * √Q +
        2 * Real.exp (12 * n) * n * A₂ / √m * √F := by ring
    _ ≤ _ := by gcongr

/-- **The segment bound of (5.76) for two field energies of the cavity system.** Let `V₀, V₁` be
field energies with `|V₀| ≤ B` and `|V₁ - V₀| ≤ δ`, and let the observable `Φ(σ, Y)` of the spins
and of the fields of the replicas be dominated by a spin observable `|f|`. Then the averages of `Φ`
for the two energies differ by at most `e^{2 n δ} √E⟨f²⟩₀ √E⟨(∑_r (V₁ - V₀)(Y_r))²⟩₀`, where both
averages on the right are those of the energy `V₀`. -/
theorem abs_integral_integral_nuBg_sub_le_of_segment {N M : ℕ} {ι : Type*} [Fintype ι]
    {V₀ V₁ : (Fin M → ℝ) → ℝ} (hV₀ : Measurable V₀) (hV₁ : Measurable V₁) {B δ : ℝ}
    (hB₀ : ∀ S, |V₀ S| ≤ B) (hδ : ∀ S, |V₁ S - V₀ S| ≤ δ)
    (J : Finset (Fin M)) (t q φ ψ : ℝ) {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ]
    [NeZero ρ] {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold] (v : ℝ≥0)
    {Φ : (ι → PerceptronSpin N) → (ι → Fin M → ℝ) → ℝ} {f : (ι → PerceptronSpin N) → ℝ}
    (hΦ : Measurable (uncurry Φ)) (hΦf : ∀ σ Y, |Φ σ Y| ≤ |f σ|) :
    |𝔼νBg⟨Φ (fun r => (σ r).1.1) (fun r => cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r))⟩[
          p, σ; ρ, ι, V₁, J, t, q, φ, ψ,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
      𝔼νBg⟨Φ (fun r => (σ r).1.1) (fun r => cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r))⟩[
          p, σ; ρ, ι, V₀, J, t, q, φ, ψ,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]| ≤
      Real.exp (2 * (Fintype.card ι : ℝ) * δ) *
        √(𝔼νBg⟨f (fun r => (σ r).1.1) ^ 2⟩[p, σ; ρ, ι, V₀, J, t, q, φ, ψ,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) *
        √(𝔼νBg⟨(∑ r, (V₁ (cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r)) -
            V₀ (cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r)))) ^ 2⟩[p, σ; ρ, ι, V₀, J, t, q, φ, ψ,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) := by
  have : NeZero ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    Measure.prod.instNeZero
  have hAint : Integrable (fun p : SmartPathDisorder N M × (Fin M → ℝ) =>
      Real.exp (2 * ((Fintype.card ι : ℝ) * (B + √(1 - t) * |p.1.2|))))
      ((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
    refine ((((integrable_exp_mul_abs_gaussianReal (v := v) (2 * ((Fintype.card ι : ℝ) *
      √(1 - t)))).comp_snd (Pold.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))).comp_fst
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).const_mul
          (Real.exp (2 * ((Fintype.card ι : ℝ) * B)))).congr (ae_of_all _ fun p => ?_)
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  have hdiff (p : SmartPathDisorder N M × (Fin M → ℝ)) (x : SmartPathState N M × (Fin M → ℝ)) :
      cavityFieldEnergyBg V₁ J t q φ ψ p.1 p.2 x - cavityFieldEnergyBg V₀ J t q φ ψ p.1 p.2 x =
        V₁ (cavityFieldVecBg J t q φ ψ p.1 p.2 x) - V₀ (cavityFieldVecBg J t q φ ψ p.1 p.2 x) := by
    rw [cavityFieldEnergyBg_def, cavityFieldEnergyBg_def, add_sub_add_left_eq_sub]
  have hspin : Measurable fun b : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (ι → SmartPathState N M × (Fin M → ℝ)) => fun r : ι => (b.2 r).1.1 := by fun_prop
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |f x|
  have hseg := abs_integral_integral_pi_tilted_sub_le_of_segment (R := ι)
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (E₀ := fun p x => cavityFieldEnergyBg V₀ J t q φ ψ p.1 p.2 x)
    (E₁ := fun p x => cavityFieldEnergyBg V₁ J t q φ ψ p.1 p.2 x)
    (measurable_cavityFieldEnergyBg hV₀ J t q φ ψ) (measurable_cavityFieldEnergyBg hV₁ J t q φ ψ)
    (A := fun p => B + √(1 - t) * |p.1.2|)
    (fun p a => abs_cavityFieldEnergyBg_le hB₀ J t q φ ψ p.1 p.2 a) hAint
    (fun p a => (congrArg abs (hdiff p a)).trans_le (hδ _))
    (Φ := fun p σ => Φ (fun r => (σ r).1.1) fun r => cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r))
    (φ := fun p σ => |f fun r => (σ r).1.1|)
    (hΦ.comp (hspin.prodMk (measurable_pi_iff.2 fun r => measurable_cavityFieldVecBg_comp J t q φ ψ
      (by fun_prop) (by fun_prop) (by fun_prop))))
    (((measurable_of_finite f).comp hspin).norm) (fun p σ => hΦf _ _) (fun p σ => hC _)
  simpa only [sq_abs, hdiff] using hseg

/-- The density `α = |K| / (N + 1)` of the active constraints is at most `M / (N + 1)`, so the
condition `max c 1 · (M / (N + 1) D) ≤ 1` on all the constraints gives (5.49) for `α`. -/
theorem density_mul_le_one_of_max_mul_le_one {N M : ℕ} (K : Finset (Fin M)) {α c D : ℝ}
    (hD : 0 ≤ D) (hc : 0 ≤ c) (hα : α = K.card / ((N : ℝ) + 1))
    (h : max c 1 * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1) :
    (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 ∧ α * D ≤ 1 ∧ c * (α * D) ≤ 1 := by
  have h0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) * D := by positivity
  have hαM : α * D ≤ (M : ℝ) / ((N : ℝ) + 1) * D := by
    rw [hα]
    gcongr
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin M)
  have h1 := (le_mul_of_one_le_left h0 (le_max_right c 1)).trans h
  exact ⟨h1, hαM.trans h1, (mul_le_mul_of_nonneg_left hαM hc).trans
    ((mul_le_mul_of_nonneg_right (le_max_left c 1) h0).trans h)⟩

/-- **(5.76) for a general observable, with a background angle `φ` and a spin law `ρ`.** The
cavity average at `ψ = π / 2` of the interpolating energy `interpFieldEnergy … 1` is within the
error of that of `interpFieldEnergy … 0`, where the deleted-system moments on the right are those
of the *interpolating* deleted system, `W z = bgEff[M, VK, q, φ, z]` (for `cos φ = √s`, the
`interpEff` of the book's interpolating system).  The constants are uniform in `φ` and `ρ`.

Theorem 5.4.3 for the extended deleted system (the speed bound (5.65) with the interpolating fields
`cos φ S + sin φ θ`) is `exists_integral_integral_sq_empiricalFieldBg_le`; there is no further
hypothesis.  Proof: the segment bound `abs_integral_integral_nuBg_sub_le_of_segment`, whose two
averages at `s = 0` are computed by `integral_integral_pi_tilted_interp_zero_spinBg` and bounded by
`integral_integral_pi_tilted_interp_zero_speed_sq_leBg`, both after the gluing of two copies of
`(z, ξ̂)`. -/
theorem exists_abs_integral_cavityBg_interp_sub_le :
    ∃ c₀ L : ℝ, 1 ≤ c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      (∀ x y, u x y = u y x) → ∀ n : ℕ, ∃ Kc : ℝ, 0 ≤ Kc ∧
      ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ {N M : ℕ} {J K : Finset (Fin M)},
      K = Jᶜ → J.card ≤ 3 → ∀ {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold],
      (∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) → Pold.map (fun g l => g (π l)) = Pold) →
      (∀ k ∈ K, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ))) →
      (∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0) {α : ℝ},
      α = K.card / ((N : ℝ) + 1) → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      ∀ {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {t q φ : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ},
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      ∀ {Φ : (ι → PerceptronSpin N) → (ι → Fin M → ℝ) → ℝ}
        {f : (ι → PerceptronSpin N) → ℝ}, Measurable (uncurry Φ) →
      (∀ σ Y, |Φ σ Y| ≤ |f σ|) →
      |𝔼νBg⟨Φ (fun r => (σ r).1.1) (fun r => cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ r))⟩[
            p, σ; ρ, ι, interpFieldEnergy (1 / ((N : ℝ) + 1)) u γ J 1, J, t, q, φ, Real.pi / 2,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
        𝔼νBg⟨Φ (fun r => (σ r).1.1)
            (fun r => cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ r))⟩[
            p, σ; ρ, ι, interpFieldEnergy (1 / ((N : ℝ) + 1)) u γ J 0, J, t, q, φ, Real.pi / 2,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]| ≤
        L ^ n * (α * D) *
          √(𝔼ρ⟨f (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, VK[1 / ((N : ℝ) + 1), u, K], q, φ, z], t,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) *
          √(𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
              fun z => bgEff[M, VK[1 / ((N : ℝ) + 1), u, K], q, φ, z], t,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) +
        Kc / √((N : ℝ) + 1) *
          √(𝔼ρ⟨f (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, VK[1 / ((N : ℝ) + 1), u, K], q, φ, z], t,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) := by
  obtain ⟨c₁, L₁, hc₁, hL₁, h⟩ := exists_integral_integral_sq_empiricalFieldBg_le
  refine ⟨max c₁ 1, Real.exp 12 * (4 * max 1 (3 * Real.exp 1 * √(2 * L₁))),
    le_max_right _ _, by positivity, fun {u w w₁ D} hu hsymm n => ?_⟩
  obtain ⟨K₁, hK₁, hK⟩ := h hu hsymm
  refine ⟨2 * Real.exp (12 * n) * n * √(18 * Real.exp 1 ^ 2 * K₁ + 41 * D ^ 2), by positivity,
    fun {ι} _ hn {N M J K} hKJ hJ {Pold} _ hexch hstd hint v {α} hα hαD {ρ} _ _ {t q φ} ht hq
      {γ} hγfix {Φ f} hΦ hΦf => ?_⟩
  subst hKJ hn
  have hγm : Measurable γ :=
    measurable_of_tiltedFieldOperator_fixedPoint_pairPotential hu (by fun_prop) hγfix
  have hD : 0 ≤ D := hu.D_nonneg
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  obtain ⟨hMD, hαD1, hc₁αD⟩ := density_mul_le_one_of_max_mul_le_one Jᶜ hD hc₁.le hα hαD
  have hγb : ∀ y, |γ y| ≤ α * D := fun y => by
    rw [hγfix y]
    exact abs_tiltedFieldOperator_le hα0 hu.abs_le _ y
  have hα' : α = 1 / ((N : ℝ) + 1) * ((Jᶜ).card : ℝ) := by rw [hα]; ring
  have hc0 : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
  have hVm (s : ℝ) : Measurable (interpFieldEnergy (1 / ((N : ℝ) + 1)) u γ J s) :=
    measurable_interpFieldEnergy hu.measurable_uncurry hγm s
  have hseg := abs_integral_integral_nuBg_sub_le_of_segment (ι := ι) (hVm 0) (hVm 1)
    (abs_interpFieldEnergy_le hu.abs_le hγb ⟨le_rfl, zero_le_one⟩)
    (abs_interpFieldEnergy_sub_le hu.abs_le hγb) J t q φ (Real.pi / 2) (ρ := ρ) (Pold := Pold) v
    hΦ hΦf
  rw [integral_integral_pi_tilted_interp_zero_spinBg (R := ι) (u := u)
    (c := 1 / ((N : ℝ) + 1)) hu.measurable_uncurry hu.abs_le hγm hγb (ρ := ρ) J t q φ
    (P := smartPathDisorder Pold v) (fun s => f s ^ 2)] at hseg
  have hspeed := integral_integral_pi_tilted_interp_zero_speed_sq_leBg hu hsymm (R := ι) (J := J)
    (K := Jᶜ) rfl hc0 hα' hγm hγb (q := q) t φ (ρ := ρ) (P := smartPathDisorder Pold v)
    (Sb := L₁ * (α * D) ^ 2 * 𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
      fun z => bgEff[M, VK[(1 / ((N : ℝ) + 1)), u, Jᶜ], q, φ, z], t,
      (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] +
      K₁ / ((N : ℝ) + 1)) fun y =>
    (integral_integral_nuBg_fin_one ρ (VK[1 / ((N : ℝ) + 1), u, Jᶜ]) ∅ t q φ φ
      (fun p a => Aemp[1 / ((N : ℝ) + 1), u, γ, Jᶜ, y,
        cavityFieldVecBg (∅ : Finset (Fin M)) t q φ φ p.1 p.2 a] ^ 2) _).symm.le.trans
      (hK hexch hstd hint v hα hc₁αD (ρ := ρ) (φ := φ) ht hq hγfix y)
  have hδ6 : |1 / ((N : ℝ) + 1)| * J.card * M * D + J.card * (α * D) ≤ 6 := by
    rw [abs_of_nonneg hc0]
    calc 1 / ((N : ℝ) + 1) * J.card * M * D + J.card * (α * D)
        = J.card * ((M : ℝ) / ((N : ℝ) + 1) * D + α * D) := by ring
      _ ≤ 6 := (mul_le_mul (Nat.cast_le_ofNat.2 hJ) (add_le_add hMD hαD1) (by positivity)
          (by norm_num)).trans_eq (by norm_num)
  exact abs_le_of_segment_speed_bound hL₁ hK₁ (Fintype.card ι) (j := J.card) (a := α * D)
    (m := (N : ℝ) + 1) (Nat.cast_nonneg _)
    (Nat.cast_le_ofNat.2 hJ) (mul_nonneg hα0 hD) hαD1 hδ6
    (integral_nonneg fun p => integral_nonneg fun τ => sq_nonneg _)
    (le_add_of_nonneg_left (Nat.cast_nonneg N)) hspeed <| hseg.trans <| by
      gcongr
      exact le_mul_of_one_le_left (Real.exp_pos _).le one_le_two

/-- **(5.76) for a general observable: the cavity average at `s = 1` is within the error of the
average at `s = 0`.** There are universal constants `c₀ ≥ 1, L` such that, for a symmetric
two-body potential, `n` replicas and the removed set `J` (`|J| ≤ 3`, `K = Jᶜ` active), with the
density bound `c₀ M D / (N + 1) ≤ 1` on all `M` constraints, any observable `Φ(σ, Y)` of the spins
and of the interpolated fields dominated by a spin observable `|f|`:
`|ν_{t,0}(Φ) - ν^{(0)}(Φ)| ≤ Lⁿ α D (E⟨f²⟩)^{1/2} (E⟨(R₁₂-q)²⟩)^{1/2} + K/√(N+1) (E⟨f²⟩)^{1/2}`,
where `ν^{(0)}` is the `s = 0` average (energy `𝓔(0)`, independent factors).
Proof: the case `φ = 0`, `ρ` the counting measure of `exists_abs_integral_cavityBg_interp_sub_le`
(cavity of Section 5.3 by `cavityFieldVec_eq_bg`, `cavityFieldEnergy_eq_bg`; effective energy `V` by
`bgEff_zero`).  The error is `K/√(N+1)`, not the book's `K/N`. -/
theorem exists_abs_integral_cavity_interp_sub_le :
    ∃ c₀ L : ℝ, 1 ≤ c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      (∀ x y, u x y = u y x) → ∀ n : ℕ, ∃ Kc : ℝ, 0 ≤ Kc ∧
      ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ {N M : ℕ} {J K : Finset (Fin M)},
      K = Jᶜ → J.card ≤ 3 → ∀ {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold],
      (∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) → Pold.map (fun g l => g (π l)) = Pold) →
      (∀ k ∈ K, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ))) →
      (∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0) {α : ℝ},
      α = K.card / ((N : ℝ) + 1) → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 → ∀ {t q : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ},
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      ∀ {Φ : (ι → PerceptronSpin N) → (ι → Fin M → ℝ) → ℝ}
        {f : (ι → PerceptronSpin N) → ℝ}, Measurable (uncurry Φ) →
      (∀ σ Y, |Φ σ Y| ≤ |f σ|) →
      |𝔼ν⟨Φ (fun r => (σ r).1.1) (fun r => cavityFieldVec J t q (Real.pi / 2) p.1 p.2 (σ r))⟩[
            p, σ; ι, interpFieldEnergy (1 / ((N : ℝ) + 1)) u γ J 1, J, t, q, Real.pi / 2,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
        𝔼ν⟨Φ (fun r => (σ r).1.1) (fun r => cavityFieldVec J t q (Real.pi / 2) p.1 p.2 (σ r))⟩[
            p, σ; ι, interpFieldEnergy (1 / ((N : ℝ) + 1)) u γ J 0, J, t, q, Real.pi / 2,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]| ≤
        L ^ n * (α * D) *
          √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, VK[1 / ((N : ℝ) + 1), u, K], t,
              smartPathDisorder Pold v]) *
          √(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; VK[1 / ((N : ℝ) + 1), u, K], t,
              smartPathDisorder Pold v]) +
        Kc / √((N : ℝ) + 1) *
          √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, VK[1 / ((N : ℝ) + 1), u, K], t,
              smartPathDisorder Pold v]) := by
  obtain ⟨c₀, L, hc₀, hL, H⟩ := exists_abs_integral_cavityBg_interp_sub_le
  refine ⟨c₀, L, hc₀, hL, fun {u w w₁ D} hu hsymm n => ?_⟩
  obtain ⟨Kc, hKc, Hn⟩ := H hu hsymm n
  refine ⟨Kc, hKc, fun {ι} _ hn {N M J K} hKJ hJ {Pold} _ hexch hstd hint v {α} hα hαD {t q} ht hq
    {γ} hγfix {Φ f} hΦ hΦf => ?_⟩
  have h := Hn hn hKJ hJ hexch hstd hint v hα hαD (ρ := Measure.count) (t := t) (q := q)
    (φ := 0) ht hq hγfix hΦ hΦf
  have hE : ∀ (V : (Fin M → ℝ) → ℝ) (p : SmartPathDisorder N M × (Fin M → ℝ)),
      cavityFieldEnergyBg V J t q 0 (Real.pi / 2) p.1 p.2 =
        cavityFieldEnergy V J t q (Real.pi / 2) p.1 p.2 := fun V p =>
    funext fun x => (cavityFieldEnergy_eq_bg V J t q (Real.pi / 2) p.1 p.2 x).symm
  have hF : ∀ (p : SmartPathDisorder N M × (Fin M → ℝ)) (a : SmartPathState N M × (Fin M → ℝ)),
      cavityFieldVecBg J t q 0 (Real.pi / 2) p.1 p.2 a =
        cavityFieldVec J t q (Real.pi / 2) p.1 p.2 a := fun p a =>
    (cavityFieldVec_eq_bg J t q (Real.pi / 2) p.1 p.2 a).symm
  have e1 : ∀ V : (Fin M → ℝ) → ℝ,
      𝔼νBg⟨Φ (fun r => (σ r).1.1)
          (fun r => cavityFieldVecBg J t q 0 (Real.pi / 2) p.1 p.2 (σ r))⟩[
          p, σ; Measure.count, ι, V, J, t, q, 0, Real.pi / 2,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
        𝔼ν⟨Φ (fun r => (σ r).1.1) (fun r => cavityFieldVec J t q (Real.pi / 2) p.1 p.2 (σ r))⟩[
          p, σ; ι, V, J, t, q, Real.pi / 2,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] :=
    fun V => by simp only [hE, hF]; rfl
  have hf2 : 𝔼ρ⟨f (fun r => (σ r).1) ^ 2⟩[p, σ; Measure.count, ι,
        fun z => bgEff[M, VK[1 / ((N : ℝ) + 1), u, K], q, 0, z], t,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, VK[1 / ((N : ℝ) + 1), u, K], t,
        smartPathDisorder Pold v] :=
    integral_integral_pi_tilted_smartPathFieldEnergy_zero_angle (ρ := Measure.count)
      (VK[1 / ((N : ℝ) + 1), u, K]) q t (fun _ τ => f (fun r => (τ r).1) ^ 2)
      (smartPathDisorder Pold v)
  have hR : 𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; Measure.count, Fin 2,
        fun z => bgEff[M, VK[1 / ((N : ℝ) + 1), u, K], q, 0, z], t,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; VK[1 / ((N : ℝ) + 1), u, K], t, smartPathDisorder Pold v] :=
    integral_integral_pi_tilted_smartPathFieldEnergy_zero_angle (ρ := Measure.count)
      (VK[1 / ((N : ℝ) + 1), u, K]) q t (fun ω τ => R₁₂[N, τ, q] ^ 2) (smartPathDisorder Pold v)
  rw [e1, e1, hf2, hR] at h
  exact h

/-- **Proposition 5.5.1, (5.69).** With `ν_{t,0}(f)` the cavity average of `f` at the angle `π / 2`
(`v = 0`) for the full energy `pairFieldEnergy` and `E⟨·⟩_{t,~}` the smart-path average of the
deleted system `K = Jᶜ`: `|ν_{t,0}(f) - E⟨f⟩_{t,~}| ≤ Lⁿ α D (E⟨f²⟩)^{1/2} (E⟨(R₁₂-q)²⟩)^{1/2} +
K/√N (E⟨f²⟩)^{1/2}` (the book writes `⟨f⟩_{t,~}` without `E`, and `K/N`; see DESIGN.md).
The `n` replicas are indexed by any finite type `ι` with `Fintype.card ι = n`. -/
theorem exists_abs_sub_integral_cavity_le_of_card :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      (∀ x y, u x y = u y x) → ∀ n : ℕ, ∃ Kc : ℝ, 0 ≤ Kc ∧
      ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ {N M : ℕ} {J K : Finset (Fin M)},
      K = Jᶜ → J.card ≤ 3 → ∀ {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold],
      (∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) → Pold.map (fun g l => g (π l)) = Pold) →
      (∀ k ∈ K, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ))) →
      (∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0) {α : ℝ},
      α = K.card / ((N : ℝ) + 1) → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 → ∀ {t q : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ},
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      ∀ f : (ι → PerceptronSpin N) → ℝ,
      |𝔼ν⟨f (fun r => (σ r).1.1)⟩[p, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q,
            Real.pi / 2,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
        𝔼ᴿ⟨f (fun r => (σ r).1)⟩[ω, σ; ι, VK[1 / ((N : ℝ) + 1), u, K], t,
            smartPathDisorder Pold v]| ≤
        L ^ n * (α * D) *
          √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, VK[1 / ((N : ℝ) + 1), u, K], t,
              smartPathDisorder Pold v]) *
          √(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; VK[1 / ((N : ℝ) + 1), u, K], t,
              smartPathDisorder Pold v]) +
        Kc / √((N : ℝ) + 1) *
          √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, VK[1 / ((N : ℝ) + 1), u, K], t,
              smartPathDisorder Pold v]) := by
  obtain ⟨c₀, L, hc₀, hL, h⟩ := exists_abs_integral_cavity_interp_sub_le
  refine ⟨c₀, L, by linarith, hL, fun {u w w₁ D} hu hsymm n => ?_⟩
  obtain ⟨Kc, hKc, hK⟩ := h hu hsymm n
  refine ⟨Kc, hKc, fun {ι} _ hn {N M J K} hKJ hJ {Pold} _ hexch hstd hint v {α} hα hαD {t q} ht hq
    {γ} hγfix f => ?_⟩
  have hKJ' := hKJ
  subst hKJ
  have hγm : Measurable γ :=
    measurable_of_tiltedFieldOperator_fixedPoint_pairPotential hu (by fun_prop) hγfix
  have h1 := hK hn hKJ' hJ hexch hstd hint v hα hαD ht hq hγfix
    (Φ := fun σ _ => f σ) (f := f) (by fun_prop) (fun σ Y => le_rfl)
  have hγb : ∀ y, |γ y| ≤ α * D := fun y => by
    rw [hγfix y]
    exact abs_tiltedFieldOperator_le (by rw [hα]; positivity) hu.abs_le _ y
  rw [interpFieldEnergy_one] at h1
  rw [integral_integral_pi_tilted_interp_zero_spin (c := 1 / ((N : ℝ) + 1)) hγm hγb J t q v f]
    at h1
  exact h1

/-- **Proposition 5.5.1, (5.70).** With `B_0` of (5.36) at the angle `π / 2`, `J = {k₀, k₁, k₂}`
and `r*` of (5.67):
`|ν_{t,0}(α² B_0 f) - r* E⟨f⟩_{t,~}| ≤ Lⁿ α D (E⟨f²⟩)^{1/2} (E⟨(R₁₂-q)²⟩)^{1/2}
+ K/√N (E⟨f²⟩)^{1/2}`.
The factor `α²` is placed inside the observable (linearity). The `n` replicas are indexed by any
finite type `ι` with `Fintype.card ι = n`; `r₁ ≠ r₂` lie in `ι`. -/
theorem exists_abs_sub_integral_cavity_pairTriple_le_of_card :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      (∀ x y, u x y = u y x) → ∀ n : ℕ, ∃ Kc : ℝ, 0 ≤ Kc ∧
      ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M}
      {r₁ r₂ : ι} {J K : Finset (Fin M)}, J = {k₀, k₁, k₂} → K = Jᶜ → k₀ ≠ k₁ → k₀ ≠ k₂ →
      k₁ ≠ k₂ → r₁ ≠ r₂ → ∀ {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold],
      (∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) → Pold.map (fun g l => g (π l)) = Pold) →
      (∀ k ∈ K, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ))) →
      (∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0) {α : ℝ},
      α = K.card / ((N : ℝ) + 1) → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 → ∀ {t q : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ},
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      ∀ f : (ι → PerceptronSpin N) → ℝ,
      |𝔼ν⟨α ^ 2 * pairTripleWeight w J t q (Real.pi / 2) k₀ k₁ k₂ r₁ r₂ p σ *
            f (fun r => (σ r).1.1)⟩[p, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q,
            Real.pi / 2,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
        (∫ z, (∫ ξ, deriv γ (√q * z + √(1 - q) * ξ)
            ∂((gaussianReal 0 1).tilted fun ξ => γ (√q * z + √(1 - q) * ξ))) ^ 2
          ∂(gaussianReal 0 1)) *
        𝔼ᴿ⟨f (fun r => (σ r).1)⟩[ω, σ; ι, VK[1 / ((N : ℝ) + 1), u, K], t,
            smartPathDisorder Pold v]| ≤
        L ^ n * (α * D) *
          √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, VK[1 / ((N : ℝ) + 1), u, K], t,
              smartPathDisorder Pold v]) *
          √(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; VK[1 / ((N : ℝ) + 1), u, K], t,
              smartPathDisorder Pold v]) +
        Kc / √((N : ℝ) + 1) *
          √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, VK[1 / ((N : ℝ) + 1), u, K], t,
              smartPathDisorder Pold v]) := by
  obtain ⟨c₀, L, hc₀, hL, h⟩ := exists_abs_integral_cavity_interp_sub_le
  refine ⟨c₀, L, by linarith, hL, fun {u w w₁ D} hu hsymm n => ?_⟩
  obtain ⟨Kc, hKc, hK⟩ := h hu hsymm n
  refine ⟨Kc, hKc, fun {ι} _ hn {N M k₀ k₁ k₂ r₁ r₂ J K} hJ hKJ h01 h02 h12 hr {Pold} _ hexch hstd
    hint v {α} hα hαD {t q} ht hq {γ} hγfix f => ?_⟩
  have hKJ' := hKJ
  have hJ' := hJ
  subst hKJ hJ
  have hD : 0 ≤ D := hu.D_nonneg
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hαM : α ≤ (M : ℝ) / ((N : ℝ) + 1) := by
    rw [hα]
    gcongr
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin M)
  have hαD1 : α * D ≤ 1 := by
    have h0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) * D := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hαM hD]
  have h1 := hK hn hKJ' (Finset.card_le_three) hexch hstd hint v hα hαD ht hq hγfix
    (Φ := fun σ Y => α ^ 2 * (w (Y r₁ k₀) (Y r₁ k₁) * w (Y r₂ k₀) (Y r₂ k₂)) * f σ) (f := f)
    (by
      have hm := hu.measurable_partial
      have hY (r : ι) (k : Fin M) : Measurable fun p : (ι → PerceptronSpin N) ×
          (ι → Fin M → ℝ) => p.2 r k := by fun_prop
      exact ((measurable_const.mul (((hm.comp ((hY r₁ k₀).prodMk (hY r₁ k₁))).mul
        (hm.comp ((hY r₂ k₀).prodMk (hY r₂ k₂)))))).mul
          ((measurable_of_finite f).comp measurable_fst)))
    (fun σ Y => by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (abs_sq_mul_mul_le hu.abs_partial_le hαD1 hα0 _ _ _ _))
  rw [interpFieldEnergy_one] at h1
  have h3 := integral_integral_pi_tilted_interp_zero_pairTriple (c := 1 / ((N : ℝ) + 1)) hu
    hγfix (J := {k₀, k₁, k₂}) (k₀ := k₀) (k₁ := k₁) (k₂ := k₂) (by simp) (by simp) (by simp)
    h01 h02 h12 hr t v (Pold := Pold) f
  rw [← h3]
  exact h1

end SpinGlasses
