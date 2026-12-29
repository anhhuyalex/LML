/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtAddSq
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MulAddBound
import LeanMachineLearning.ForMathlib.Probability.Moments.ConditionalTransfer
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.DecoupledEndpoint
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceBase
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityBgNotation
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathBounds
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathCavityBound
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathDisorderDerivative

/-!
# Section 5.5, second part: the endpoints of the smart path for the overlap observable

Talagrand, *Spin Glasses* Vol. I, Section 5.5, the ingredients of (5.84)--(5.85) that concern the
observable `g = (ε₁ε₂ - q)(R⁻₁₂ - q)` and the endpoints `t = 0, 1` of the smart path.

* `SpinGlasses.integrable_integral_pi_smartPathFieldEnergy`,
  `SpinGlasses.integrable_spin_pi_smartPathFieldEnergy`: integrability of replica Gibbs averages
  of spin observables, in the disorder and in the spins;
* `SpinGlasses.integral_gObs_zero_eq_zero`: Lemma 5.2.1 at `t = 0`, `ν₀(g) = 0` when
  `q = E tanh²(z √v)` (used for (5.84));
* `SpinGlasses.abs_sub_endpoints_le`: the fundamental theorem of calculus along the smart path,
  `|ν_1(f) - ν_0(f)| ≤ C` if `|ν_s'(f)| ≤ C` on `(0, 1)`;
* `SpinGlasses.sqrt_gObs_sq_le_of_forall_le_mul_add`: the square-root step of (5.85) for any
  average that respects affine bounds;
* `SpinGlasses.integral_integral_pi_smartPathFieldEnergy_le_mul_add`: the averages along the smart
  path respect affine bounds;
* `SpinGlasses.sqrt_integral_gObs_sq_le`: `ν(g²)^{1/2} ≤ 2 (ν((R₁₂ - q)²)^{1/2} + 1/(N+1))`;
* `SpinGlasses.sq_sub_le_two_mul_add_gibbsOverlapVar`: `(q - q')² ≤ 2 ν((R₁₂ - q)²) +
  2 ν((R₁₂ - q')²)` for the original Gibbs measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-- **The replica Gibbs average of a spin observable is integrable in the disorder.** -/
theorem integrable_integral_pi_smartPathFieldEnergy {N M : ℕ} {R : Type*} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B) (s : ℝ)
    (P : Measure (SmartPathDisorder N M)) [IsFiniteMeasure P] (G : (R → PerceptronSpin N) → ℝ) :
    Integrable (fun ω => ∫ σ : R → SmartPathState N M, G (fun r => (σ r).1)
      ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathFieldEnergy V s ω))) P := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite G
  refine Integrable.of_bound (measurable_integral_pi_tilted (μ := smartPathBase N M)
    (measurable_smartPathFieldEnergy hV s)
    ((measurable_spin_only G).comp measurable_snd)).aestronglyMeasurable |C|
    (ae_of_all _ fun ω => ?_)
  have := isProbabilityMeasure_tilted_smartPathFieldEnergy (μ := smartPathBase N M) hV hB ω s
  rw [Real.norm_eq_abs]
  exact abs_integral_le_of_forall_abs_le _ fun σ => (hC _).trans (le_abs_self _)

/-- **Fundamental theorem of calculus along the smart path.** -/
theorem abs_sub_endpoints_le {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D)
    (N M : ℕ) (v : ℝ≥0) (f : (Fin 2 → PerceptronSpin N) → ℝ) {C : ℝ}
    (hC : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |deriv (fun s => 𝔼ᴿ⟨f (fun r => (σ r).1)⟩[ω, σ; Fin 2,
          pairFieldEnergy (1 / ((N : ℝ) + 1)) u, s,
          smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v]) t| ≤ C) :
    |𝔼ᴿ⟨f (fun r => (σ r).1)⟩[ω, σ; Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
        smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v] -
      𝔼ᴿ⟨f (fun r => (σ r).1)⟩[ω, σ; Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 0,
        smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v]| ≤ C := by
  have hfield := hu.toField (M := M) (1 / ((N : ℝ) + 1))
  have hcont := continuousOn_integral_integral_pi_smartPathFieldEnergy (N := N) (M := M)
    (ρ := (Measure.count : Measure (PerceptronSpin N))) (R := Fin 2) hfield.continuous
    hfield.abs_le
    (Pold := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) v f
  rw [← smartPathBase_eq] at hcont
  have h := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo (C := C) hcont
    (fun t ht => by
      have hd := hasDerivAt_integral_integral_pi_pairFieldEnergy (N := N) (M := M)
          (ρ := (Measure.count : Measure (PerceptronSpin N))) (R := Fin 2) ht
        hu (1 / ((N : ℝ) + 1)) v
        (Pold := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) f
      rw [← smartPathBase_eq] at hd
      exact ⟨_, hd, by rw [← hd.deriv]; exact hC t ht⟩) (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩
  simpa using h


/-- **Variance bound ⇒ distance of centres.** -/
theorem sq_sub_le_two_mul_add_gibbsOverlapVar {u : ℝ → ℝ → ℝ} (hu : Measurable (uncurry u))
    (N M : ℕ) (q q' : ℝ) :
    (q - q') ^ 2 ≤ 2 * GibbsOverlapVar[N, M, u, q] + 2 * GibbsOverlapVar[N, M, u, q'] := by
  have hE : ∀ τ : Fin (N + 1) → ℤˣ, Measurable fun g : Fin M → Fin (N + 1) → ℝ =>
      1 / ((N : ℝ) + 1) * ∑ p : Fin M × Fin M with (Prod.fst p) < (Prod.snd p),
        u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g (Prod.fst p) i * ((τ i : ℤ) : ℝ))
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g (Prod.snd p) i * ((τ i : ℤ) : ℝ)) := fun τ =>
    (Finset.measurable_sum _ fun p _ => hu.comp (f := fun g : Fin M → Fin (N + 1) → ℝ =>
      ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g p.1 i * ((τ i : ℤ) : ℝ),
        (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g p.2 i * ((τ i : ℤ) : ℝ))) (by fun_prop)).const_mul _
  refine sub_sq_le_two_mul_integral_integral_add (fun g => .of_discrete) (fun c => ?_) q q'
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite fun σ : Fin 2 → Fin (N + 1) → ℤˣ =>
    ((∑ i, (((σ 0 i : ℤˣ) : ℤ) : ℝ) * (((σ 1 i : ℤˣ) : ℤ) : ℝ)) / ((N : ℝ) + 1) - c) ^ 2
  exact integrable_of_measurable_bound (measurable_integral_pi_count_tilted hE
    (Θ := fun _ σ => ((∑ i, (((σ 0 i : ℤˣ) : ℤ) : ℝ) * (((σ 1 i : ℤˣ) : ℤ) : ℝ)) /
      ((N : ℝ) + 1) - c) ^ 2) fun σ => measurable_const)
    fun g => abs_integral_le_of_forall_abs_le _ hC

/-- **Lemma 5.2.1 at `t = 0`, applied to (5.84).**  For a measurable field energy `V` bounded
above, if `q = E tanh²(z √v)` then `ν₀((ε₁ε₂ - q)(R⁻₁₂ - q)) = 0`: by
`integral_pi_tilted_spinLaw_decoupled_endpoint` without external field, the Gibbs average at fixed
`(g, a, y)` is `tanh² y - q` times a number independent of `y ∼ 𝒩(0, v)`. -/
theorem integral_gObs_zero_eq_zero {N M : ℕ} {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) {B : ℝ}
    (hB : ∀ S, V S ≤ B) (v : ℝ≥0) (q : ℝ)
    (hq : q = ∫ z, Real.tanh (z * √(v : ℝ)) ^ 2 ∂gaussianReal 0 1) :
    𝔼ᴿ⟨gObs[N, (fun r => (σ r).1), q]⟩[ω, σ; Fin 2, V, 0,
      smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
        gaussianReal 0 1) v] = 0 := by
  have hi := integrable_integral_pi_smartPathFieldEnergy (R := Fin 2) (N := N) hV hB 0
    (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) v)
    fun σ => gObs[N, σ, q]
  rw [smartPathDisorder_eq] at hi ⊢
  rw [integral_prod _ hi]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ⟨g, a⟩ => ?_)
  have h (y : ℝ) := integral_pi_tilted_spinLaw_decoupled_endpoint hV hB (fun _ : Fin N → ℤˣ => 0)
    0 y q g a fun ρ => (∑ i, ((ρ 0 i : ℤˣ) : ℝ) * ((ρ 1 i : ℤˣ) : ℝ)) / ((N : ℝ) + 1) - q
  simp only [mul_zero, add_zero, Real.exp_zero, ENNReal.ofReal_one, zero_add] at h
  rw [show (fun _ => 1 : PerceptronSpin N → ENNReal) = 1 from rfl, withDensity_one,
    ← smartPathBase_eq] at h
  simp only [h, integral_mul_const]
  have ht : Integrable (fun y : ℝ => Real.tanh y ^ 2) (gaussianReal 0 v) :=
    integrable_tanh_sq id aemeasurable_id
  rw [integral_sub ht (integrable_const q),
    integral_tanh_sq_gaussianReal, ← hq]
  simp

/-- Pointwise Minkowski step of (5.85): for two replicas of the spins,
`((ε₁ε₂ - q)(R⁻₁₂ - q))² ≤ (1 + θ) 4 (R₁₂ - q)² + (1 + θ⁻¹) 4 (1/(N+1))²` for every `θ > 0`,
since `|ε₁ε₂ - q| ≤ 2` and `R⁻₁₂ - q = (R₁₂ - q) - ε₁ε₂/(N+1)`. -/
theorem gObs_sq_le {N : ℕ} {q : ℝ} (hq : |q| ≤ 1) {θ : ℝ} (hθ : 0 < θ)
    (t : Fin 2 → PerceptronSpin N) :
    gObs[N, t, q] ^ 2 ≤ (1 + θ) * (4 * (((∑ i, (((t 0).1 i : ℤˣ) : ℝ) * (((t 1).1 i : ℤˣ) : ℝ)) +
        (((t 0).2 : ℤˣ) : ℝ) * (((t 1).2 : ℤˣ) : ℝ)) / ((N : ℝ) + 1) - q) ^ 2) +
      (1 + θ⁻¹) * (4 * (1 / ((N : ℝ) + 1)) ^ 2) := by
  have hc0 : 0 < 1 / ((N : ℝ) + 1) := by positivity
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (((t 0).2 : ℤ) : ℝ) * (((t 1).2 : ℤ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ i : Fin N,
      ((((t 0).1 i : ℤˣ) : ℤ) : ℝ) * ((((t 1).1 i : ℤˣ) : ℤ) : ℝ) := ⟨_, rfl⟩
  have he1 : |e| = 1 := by
    simp only [he, abs_mul, abs_unit_intCast, one_mul]
  rw [← he, ← hT]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (T + e) / ((N : ℝ) + 1) - q := ⟨_, rfl⟩
  have hg : (e - q) * (T / ((N : ℝ) + 1) - q) = (e - q) * (X - e * (1 / ((N : ℝ) + 1))) := by
    rw [hX]; ring
  have h1 : |e - q| ≤ 2 := (abs_sub _ _).trans (by linarith)
  have h2 : |X - e * (1 / ((N : ℝ) + 1))| ≤ |X| + 1 / ((N : ℝ) + 1) := by
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, he1, one_mul, abs_of_pos hc0]
  rw [hg, mul_pow, ← hX]
  have h1' : (e - q) ^ 2 ≤ 4 := by
    have := abs_le.1 h1
    nlinarith
  have h2' : (X - e * (1 / ((N : ℝ) + 1))) ^ 2 ≤ (|X| + 1 / ((N : ℝ) + 1)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h3 := add_pow_le_mul_pow_add_mul_pow (abs_nonneg X) hc0.le hθ 2
  simp only [Nat.reduceSub, pow_one, sq_abs] at h3
  calc (e - q) ^ 2 * (X - e * (1 / ((N : ℝ) + 1))) ^ 2
      ≤ 4 * (|X| + 1 / ((N : ℝ) + 1)) ^ 2 :=
        mul_le_mul h1' h2' (sq_nonneg _) (by norm_num)
    _ ≤ 4 * ((1 + θ) * X ^ 2 + (1 + θ⁻¹) * (1 / ((N : ℝ) + 1)) ^ 2) := by gcongr
    _ = _ := by ring

/-- **The square-root step of (5.85) for any average.** Let `E` be a functional of two-replica spin
observables such that `F ≤ a G + c` implies `E F ≤ a E G + c`, as for every Gibbs average, quenched
or not. Then `E(g²)^{1/2} ≤ 2 (E((R₁₂ - q)²)^{1/2} + 1/(N+1))` for `g = (ε₁ε₂ - q)(R⁻₁₂ - q)`:
the bound `gObs_sq_le` with a parameter `θ > 0` is averaged and then optimised in `θ` (Minkowski in
`L²`). -/
theorem sqrt_gObs_sq_le_of_forall_le_mul_add {N : ℕ} {q : ℝ} (hq : |q| ≤ 1)
    {E : ((Fin 2 → PerceptronSpin N) → ℝ) → ℝ}
    (hE : ∀ F G a c, (∀ σ, F σ ≤ a * G σ + c) → E F ≤ a * E G + c)
    (h0 : 0 ≤ E fun σ => Rov[N, σ, q] ^ 2) :
    √(E fun σ => gObs[N, σ, q] ^ 2) ≤
      2 * (√(E fun σ => Rov[N, σ, q] ^ 2) + 1 / ((N : ℝ) + 1)) := by
  have h := le_sq_sqrt_add_sqrt_of_forall_pos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) h0)
    (by positivity : 0 ≤ 4 * (1 / ((N : ℝ) + 1)) ^ 2) fun θ hθ => by
      rw [← mul_assoc]
      exact hE _ _ _ _ fun σ => (gObs_sq_le hq hθ σ).trans_eq (by rw [mul_assoc])
  have h4 (x : ℝ) : √(4 * x) = 2 * √x := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq zero_le_two]
  rw [h4, h4, Real.sqrt_sq (by positivity), ← mul_add] at h
  exact Real.sqrt_le_iff.2 ⟨by positivity, h⟩

/-- **Affine comparison along the smart path.** If `F ≤ a G + c` pointwise on spin configurations,
then the quenched replica averages satisfy the same inequality, for a measurable field energy `V`
bounded above. -/
theorem integral_integral_pi_smartPathFieldEnergy_le_mul_add {N M : ℕ} {R : Type*} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B) (s : ℝ)
    (P : Measure (SmartPathDisorder N M)) [IsProbabilityMeasure P]
    (F G : (R → PerceptronSpin N) → ℝ) (a c : ℝ) (h : ∀ σ, F σ ≤ a * G σ + c) :
    𝔼ᴿ⟨F (fun r => (σ r).1)⟩[ω, σ; R, V, s, P] ≤
      a * 𝔼ᴿ⟨G (fun r => (σ r).1)⟩[ω, σ; R, V, s, P] + c := by
  have (ω : SmartPathDisorder N M) :=
    isProbabilityMeasure_tilted_smartPathFieldEnergy (μ := smartPathBase N M) hV hB ω s
  exact integral_integral_le_mul_integral_integral_add
    (fun ω => integrable_spin_pi_smartPathFieldEnergy _ _ F)
    (fun ω => integrable_spin_pi_smartPathFieldEnergy _ _ G)
    (integrable_integral_pi_smartPathFieldEnergy hV hB s P F)
    (integrable_integral_pi_smartPathFieldEnergy hV hB s P G) fun _ _ => h _

/-- **`ν(g²)^{1/2} ≤ 2 (ν((R₁₂ - q)²)^{1/2} + 1/(N+1))`** for `g = (ε₁ε₂ - q)(R⁻₁₂ - q)`, at every
point of the smart path of a measurable field energy `V` bounded above
(`sqrt_gObs_sq_le_of_forall_le_mul_add`). -/
theorem sqrt_integral_gObs_sq_le {N M : ℕ} {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) {B : ℝ}
    (hB : ∀ S, V S ≤ B) (v : ℝ≥0) {q : ℝ} (hq : |q| ≤ 1) (s : ℝ) :
    √(𝔼ᴿ⟨gObs[N, (fun r => (σ r).1), q] ^ 2⟩[ω, σ; Fin 2, V, s,
        smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v]) ≤
      2 * (√(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; V, s,
          smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v]) + 1 / ((N : ℝ) + 1)) :=
  sqrt_gObs_sq_le_of_forall_le_mul_add hq
    (E := fun F => 𝔼ᴿ⟨F (fun r => (σ r).1)⟩[ω, σ; Fin 2, V, s, smartPathDisorder
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) v])
    (integral_integral_pi_smartPathFieldEnergy_le_mul_add hV hB s _)
    (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)

end SpinGlasses
