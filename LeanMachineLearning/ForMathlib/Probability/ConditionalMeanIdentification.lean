/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.L2Space
public import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Identifying a random variable as a function of another from test functions

* `ProbabilityTheory.integral_comp_mul_eq_of_forall_boundedContinuousFunction`: if `B, C` are
  integrable and `∫ D(R) B = ∫ D(R) C` for every bounded continuous `D`, then the same holds for
  every bounded measurable `D`. The random variable `R` may take values in any Borel space where
  bounded continuous functions determine finite measures (`HasOuterApproxClosed`).
* `ProbabilityTheory.ae_eq_comp_of_forall_integral_mul_eq`: if `B` is square integrable, `a` is
  bounded measurable, `𝔼[D(R) B] = 𝔼[D(R) a(R)]` for every bounded continuous `D`, and
  `𝔼[B²] = 𝔼[a(R)²]`, then `B = a(R)` almost surely. The first condition says that `a(R)` is the
  conditional mean of `B` given `R`; the second that `B` has no variance left around it.
* `ProbabilityTheory.ae_eq_of_moments_and_add_eq_integral`: the identification step of
  Proposition 6.2 of OpenAI's perceptron paper. Moments identify an off-diagonal covariance `B`
  as `a(R)` and a diagonal `B_d` and correction `C` as constants `a_d`, `c`; then an exact identity
  `𝔼[C + B_d] = 𝔼[ρ(R) B]` becomes `c + a_d = ∫ ρ a dμ` for the law `μ` of `R`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, proof of Proposition 6.2.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace ProbabilityTheory

variable {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X] {R : Ω → X}

/-- **Bounded continuous tests of `R` determine all bounded measurable tests.** If `B, C` are
integrable and `∫ D(R) B = ∫ D(R) C` for every bounded continuous `D` on
a space where such functions determine finite measures (`HasOuterApproxClosed`), then
`∫ g(R) B = ∫ g(R) C` for every bounded measurable `g`. -/
theorem integral_comp_mul_eq_of_forall_boundedContinuousFunction (hR : AEMeasurable R P)
    {B C : Ω → ℝ} (hB : Integrable B P) (hC : Integrable C P)
    (h : ∀ D : X →ᵇ ℝ, ∫ ω, D (R ω) * B ω ∂P = ∫ ω, D (R ω) * C ω ∂P)
    {g : X → ℝ} (hg : Measurable g) {K : ℝ} (hgK : ∀ x, |g x| ≤ K) :
    ∫ ω, g (R ω) * B ω ∂P = ∫ ω, g (R ω) * C ω ∂P := by
  -- two nonnegative integrable densities with `f₁ - f₂ = B - C`
  let f₁ : Ω → ℝ := fun ω => max (B ω) 0 + max (-C ω) 0
  let f₂ : Ω → ℝ := fun ω => max (C ω) 0 + max (-B ω) 0
  have hf₁ : Integrable f₁ P := hB.pos_part.add hC.neg_part
  have hf₂ : Integrable f₂ P := hC.pos_part.add hB.neg_part
  have hf₁₂ : ∀ ω, f₁ ω - f₂ ω = B ω - C ω := fun ω => by
    simp only [f₁, f₂]
    rcases le_total (B ω) 0 with hb | hb <;> rcases le_total (C ω) 0 with hc | hc <;>
      simp [hb, hc] <;> linarith
  let μ : (Ω → ℝ) → Measure X := fun f => (P.withDensity fun ω => ENNReal.ofReal (f ω)).map R
  have hμfin : ∀ f : Ω → ℝ, Integrable f P → IsFiniteMeasure (μ f) := fun f hf =>
    have := isFiniteMeasure_withDensity_ofReal hf.2
    Measure.isFiniteMeasure_map _ _
  -- the difference of the integrals of a bounded measurable test against `μ f₁` and `μ f₂`
  have hdiff : ∀ φ : X → ℝ, Measurable φ → (∃ L, ∀ x, |φ x| ≤ L) →
      ∫ x, φ x ∂μ f₁ - ∫ x, φ x ∂μ f₂ =
        ∫ ω, φ (R ω) * B ω ∂P - ∫ ω, φ (R ω) * C ω ∂P := by
    rintro φ hφ ⟨L, hL⟩
    have hbd : ∀ᵐ ω ∂P, ‖φ (R ω)‖ ≤ L := ae_of_all _ fun ω => hL _
    have hφR : AEStronglyMeasurable (fun ω => φ (R ω)) P :=
      (hφ.comp_aemeasurable hR).aestronglyMeasurable
    have hint : ∀ f : Ω → ℝ, Integrable f P → (∀ ω, 0 ≤ f ω) →
        ∫ x, φ x ∂μ f = ∫ ω, φ (R ω) * f ω ∂P := fun f hf hf0 => by
      rw [integral_map (hR.mono_ac (withDensity_absolutelyContinuous _ _)) hφ.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul₀ (f := fun ω => ENNReal.ofReal (f ω))
          (ENNReal.measurable_ofReal.comp_aemeasurable hf.aemeasurable)
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun ω => by
        simp [ENNReal.toReal_ofReal (hf0 ω), mul_comm])
    rw [hint f₁ hf₁ fun ω => by positivity, hint f₂ hf₂ fun ω => by positivity,
      ← integral_sub (hf₁.bdd_mul hφR hbd) (hf₂.bdd_mul hφR hbd),
      ← integral_sub (hB.bdd_mul hφR hbd) (hC.bdd_mul hφR hbd)]
    exact integral_congr_ae (ae_of_all _ fun ω => by
      simp only [← mul_sub, hf₁₂])
  have := hμfin f₁ hf₁
  have := hμfin f₂ hf₂
  have hμ : μ f₁ = μ f₂ := ext_of_forall_integral_eq_of_IsFiniteMeasure fun D => by
    have h0 := hdiff D D.continuous.measurable ⟨‖D‖, fun x => D.norm_coe_le_norm x⟩
    rw [h D, sub_self] at h0
    exact sub_eq_zero.1 h0
  have h0 := hdiff g hg ⟨K, hgK⟩
  rw [hμ, sub_self] at h0
  exact sub_eq_zero.1 h0.symm

/-- **Identifying a conditional mean in `L²`.** Let `B` be square integrable on a finite measure
space, `R` a random variable with values in a space where bounded continuous functions determine
finite measures, and `a` bounded measurable. If `𝔼[D(R) B] = 𝔼[D(R) a(R)]` for every bounded
continuous `D` (so `a(R)` is the conditional mean of `B` given `R`) and `𝔼[B²] = 𝔼[a(R)²]`, then
`B = a(R)` almost surely: `𝔼[(B - a(R))²] = 𝔼[B²] - 2 𝔼[a(R) B] + 𝔼[a(R)²] = 0`. -/
theorem ae_eq_comp_of_forall_integral_mul_eq [IsFiniteMeasure P] (hR : AEMeasurable R P)
    {B : Ω → ℝ} (hB : MemLp B 2 P) {a : X → ℝ} (ha : Measurable a) {M : ℝ} (haM : ∀ x, |a x| ≤ M)
    (hmul : ∀ D : X →ᵇ ℝ, ∫ ω, D (R ω) * B ω ∂P = ∫ ω, D (R ω) * a (R ω) ∂P)
    (hsq : ∫ ω, B ω ^ 2 ∂P = ∫ ω, a (R ω) ^ 2 ∂P) :
    B =ᵐ[P] fun ω => a (R ω) := by
  have haR : AEStronglyMeasurable (fun ω => a (R ω)) P := 
    (ha.comp_aemeasurable hR).aestronglyMeasurable
  have hbd : ∀ᵐ ω ∂P, ‖a (R ω)‖ ≤ M := ae_of_all _ fun ω => haM _
  have haRi : Integrable (fun ω => a (R ω)) P := .of_bound haR M hbd
  have hBi : Integrable B P := hB.integrable one_le_two
  have haB : Integrable (fun ω => a (R ω) * B ω) P := hBi.bdd_mul haR hbd
  have ha2 : Integrable (fun ω => a (R ω) * a (R ω)) P := haRi.bdd_mul haR hbd
  have hcross := integral_comp_mul_eq_of_forall_boundedContinuousFunction hR hBi
    haRi hmul ha haM
  have hzero : ∫ ω, (B ω - a (R ω)) ^ 2 ∂P = 0 := by
    have h1 := integral_sub hB.integrable_sq (haB.const_mul 2)
    have h2 := integral_add (hB.integrable_sq.sub (haB.const_mul 2)) ha2
    simp only [Pi.sub_apply] at h1 h2
    calc ∫ ω, (B ω - a (R ω)) ^ 2 ∂P
        = ∫ ω, (B ω ^ 2 - 2 * (a (R ω) * B ω)) + a (R ω) * a (R ω) ∂P :=
          integral_congr_ae (ae_of_all _ fun ω => by ring)
      _ = ∫ ω, B ω ^ 2 ∂P - 2 * ∫ ω, a (R ω) * B ω ∂P + ∫ ω, a (R ω) * a (R ω) ∂P :=
          h2.trans (by rw [← integral_const_mul, ← h1])
      _ = 0 := by
          rw [hcross, hsq]
          simp only [sq]
          ring
  have hint : Integrable (fun ω => (B ω - a (R ω)) ^ 2) P :=
    (hB.sub (MemLp.of_bound haR M hbd)).integrable_sq
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint).1 hzero
  exact hae.mono fun ω hω => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hω)

/-- **Identifying a conditional mean in `L²`, by integrals over the law of `R`.** This is
`ae_eq_comp_of_forall_integral_mul_eq` with the right-hand sides written as integrals over the law
`μ` of `R`. -/
theorem ae_eq_comp_of_forall_integral_mul_eq_of_map_eq [IsFiniteMeasure P] (hR : AEMeasurable R P)
    {μ : Measure X} (hμ : P.map R = μ) {B : Ω → ℝ} (hB : MemLp B 2 P) {a : X → ℝ}
    (ha : Measurable a) {M : ℝ} (haM : ∀ x, |a x| ≤ M)
    (hmul : ∀ D : X →ᵇ ℝ, ∫ ω, D (R ω) * B ω ∂P = ∫ x, D x * a x ∂μ)
    (hsq : ∫ ω, B ω ^ 2 ∂P = ∫ x, a x ^ 2 ∂μ) :
    B =ᵐ[P] fun ω => a (R ω) := by
  subst hμ
  exact ae_eq_comp_of_forall_integral_mul_eq hR hB ha haM
    (fun D => by rw [hmul, integral_map (f := fun x => D x * a x) hR
      (D.continuous.measurable.mul ha).aestronglyMeasurable])
    (by rw [hsq, integral_map (f := fun x => a x ^ 2) hR (ha.pow_const 2).aestronglyMeasurable])

/-- **Identification of covariances by their moments** (OpenAI, proof of Proposition 6.2). Let
`R` have law `μ`, and let `B`, `B_d`, `C` be square integrable. Suppose that
`𝔼[D(R) B] = ∫ D a dμ` for every bounded continuous `D` and `𝔼B² = ∫ a² dμ`, with `a` bounded
measurable; that `B_d` and `C` have the first two moments of constants `a_d` and `c`; and that
`𝔼[C + B_d] = 𝔼[ρ(R) B]` for a measurable `ρ`. Then `B = a(R)`, `B_d = a_d` and `C = c` almost
surely, and `c + a_d = ∫ ρ a dμ`. In the paper `R = R₁₂`, `B = B₁₂`, `B_d = B₁₁`, `C = C₁`,
`ρ = id`, and the last identity is (6.14). -/
theorem ae_eq_of_moments_and_add_eq_integral [IsProbabilityMeasure P] (hR : AEMeasurable R P)
    {B Bd C : Ω → ℝ} (hB : MemLp B 2 P) (hBd : MemLp Bd 2 P) (hC : MemLp C 2 P)
    {a : X → ℝ} (ha : Measurable a) {M : ℝ} (haM : ∀ x, |a x| ≤ M) {ad c : ℝ}
    (hmul : ∀ D : X →ᵇ ℝ, ∫ ω, D (R ω) * B ω ∂P = ∫ x, D x * a x ∂P.map R)
    (hsq : ∫ ω, B ω ^ 2 ∂P = ∫ x, a x ^ 2 ∂P.map R)
    (hd : ∫ ω, Bd ω ∂P = ad) (hd2 : ∫ ω, Bd ω ^ 2 ∂P = ad ^ 2)
    (hc : ∫ ω, C ω ∂P = c) (hc2 : ∫ ω, C ω ^ 2 ∂P = c ^ 2) {ρ : X → ℝ} (hρ : Measurable ρ)
    (hexact : ∫ ω, (C ω + Bd ω) ∂P = ∫ ω, ρ (R ω) * B ω ∂P) :
    (B =ᵐ[P] fun ω => a (R ω)) ∧ (Bd =ᵐ[P] fun _ => ad) ∧ (C =ᵐ[P] fun _ => c) ∧
      c + ad = ∫ x, ρ x * a x ∂P.map R := by
  have hBa := ae_eq_comp_of_forall_integral_mul_eq_of_map_eq hR rfl hB ha haM hmul hsq
  refine ⟨hBa, ae_eq_const_of_integral_sq_eq_sq hBd hd hd2,
    ae_eq_const_of_integral_sq_eq_sq hC hc hc2, ?_⟩
  calc c + ad = ∫ ω, (C ω + Bd ω) ∂P := by
        rw [integral_add (hC.integrable one_le_two) (hBd.integrable one_le_two), hc, hd]
    _ = ∫ ω, ρ (R ω) * a (R ω) ∂P :=
        hexact.trans (integral_congr_ae (hBa.mono fun ω h => by simp only [h]))
    _ = ∫ x, ρ x * a x ∂P.map R :=
        (integral_map (f := fun x => ρ x * a x) hR (hρ.mul ha).aestronglyMeasurable).symm

end ProbabilityTheory
