/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CauchySchwarz
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct

/-!
# Replica Gibbs averages against the second moment of a dominating observable

For jointly measurable observables of the replicas and probability Gibbs measures `μ.tilted (E ω)`
on a probability environment, the environment-averaged Gibbs average of an observable `G` that is
dominated by `B |Φ|` is at most `B` times the square root of the environment-averaged second moment
of `Φ` (Cauchy--Schwarz in the replicas and in the environment).

* `abs_integral_integral_pi_tilted_le_mul_sqrt`: `|𝔼 ⟨G⟩| ≤ B (𝔼 ⟨Φ²⟩)^{1/2}` if `|G| ≤ B |Φ|`;
* `integral_integral_pi_tilted_abs_le_sqrt`: `𝔼 ⟨|Φ|⟩ ≤ (𝔼 ⟨Φ²⟩)^{1/2}`.
-/

@[expose] public section

open MeasureTheory Function

namespace MeasureTheory

variable {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ι] {μ : Measure α}
  [IsFiniteMeasure μ]

/-- **Gibbs average against the second moment of a dominating observable.** For a jointly
measurable energy `E` with probability Gibbs laws `μ.tilted (E ω)`, a probability law `P` on the
environment, a jointly measurable bounded replica observable `Φ`, and an observable `G` with
`|G| ≤ B |Φ|`, `|∫ ∫ G| ≤ B (∫ ∫ Φ²)^{1/2}`, the inner integrals being against the products of
the tilted laws. -/
theorem abs_integral_integral_pi_tilted_le_mul_sqrt {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω)))
    {P : Measure Ω} [IsProbabilityMeasure P] {G Φ : Ω → (ι → α) → ℝ}
    (hΦ : Measurable fun p : Ω × (ι → α) => Φ p.1 p.2) {C : ℝ} (hΦb : ∀ ω σ, |Φ ω σ| ≤ C)
    {B : ℝ} (hB : 0 ≤ B) (hGΦ : ∀ ω σ, |G ω σ| ≤ B * |Φ ω σ|) :
    |∫ ω, ∫ σ, G ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) ∂P| ≤
      B * √(∫ ω, ∫ σ, Φ ω σ ^ 2 ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) ∂P) := by
  have : ∀ ω, IsProbabilityMeasure (Measure.pi fun _ : ι => μ.tilted (E ω)) := fun ω => by
    have := hprob ω
    infer_instance
  have hΦa : Measurable fun p : Ω × (ι → α) => |Φ p.1 p.2| := by
    simpa only [Real.norm_eq_abs] using hΦ.norm
  have hΦs : Measurable fun p : Ω × (ι → α) => Φ p.1 p.2 ^ 2 := hΦ.pow_const 2
  have hU2 (ω : Ω) : MemLp (fun σ => |Φ ω σ|) 2 (Measure.pi fun _ : ι => μ.tilted (E ω)) :=
    MemLp.of_bound (hΦa.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun σ => by simpa using hΦb ω σ)
  have hUm := (measurable_integral_pi_tilted (μ := μ) hE (G := fun ω σ => |Φ ω σ|)
    hΦa).aestronglyMeasurable (μ := P)
  have hUi : Integrable (fun ω => ∫ σ, |Φ ω σ| ^ 2
      ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) P := by
    simp only [sq_abs]
    exact integrable_integral_pi_tilted hE hprob hΦs (M := C ^ 2) fun ω σ => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (neg_le_of_abs_le (hΦb ω σ)) (le_of_abs_le (hΦb ω σ))
  exact ProbabilityTheory.abs_integral_integral_le_mul_sqrt_of_abs_le (P := P)
    (μ := fun ω => Measure.pi fun _ : ι => μ.tilted (E ω)) (F := G) (U := fun ω σ => |Φ ω σ|)
    hU2 hUm hUi hB (by simp only [sq_abs]; exact le_rfl) hGΦ

/-- **First moment against second moment for replica Gibbs averages.** Under the hypotheses of
`abs_integral_integral_pi_tilted_le_mul_sqrt`, `∫ ∫ |Φ| ≤ (∫ ∫ Φ²)^{1/2}`. -/
theorem integral_integral_pi_tilted_abs_le_sqrt {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω)))
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → (ι → α) → ℝ}
    (hG : Measurable fun p : Ω × (ι → α) => G p.1 p.2) {C : ℝ} (hGb : ∀ ω σ, |G ω σ| ≤ C) :
    ∫ ω, ∫ σ, |G ω σ| ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) ∂P ≤
      √(∫ ω, ∫ σ, G ω σ ^ 2 ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) ∂P) := by
  have h := abs_integral_integral_pi_tilted_le_mul_sqrt hE hprob (P := P) (G := fun ω σ => |G ω σ|)
    hG hGb zero_le_one fun ω σ => by simp
  rw [one_mul] at h
  exact (le_abs_self _).trans h

end MeasureTheory
