/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ExpectedTilted
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaComparison

/-!
# Environment-averaged replica Gibbs averages along a segment of energies

Model-free core of the bound (5.76) in Talagrand's proof of Proposition 5.5.1. Two random
energies `E₀, E₁ : Ω → α → ℝ` differing by at most `δ` are joined by the segment
`E_s = E₀ + s (E₁ - E₀)`. For an observable `Φ(ω, σ)` of `n = |R|` replicas dominated by `φ`,
the change of the disorder average of its replica Gibbs average between the two ends is
controlled by two second moments under the base energy `E₀`.

* `MeasureTheory.hasDerivAt_integral_integral_pi_tilted_add_mul`: the derivative along a segment;
* `MeasureTheory.abs_integral_integral_pi_tilted_sub_le_of_segment`: the segment bound
  `|ν₁(Φ) - ν₀(Φ)| ≤ e^{2 n δ} ν₀(φ²)^{1/2} ν₀(G²)^{1/2}` with
  `G(σ) = ∑ᵢ (E₁ - E₀)(σᵢ)`, from the derivative of `s ↦ ν_s(Φ)`
  (`hasDerivAt_integral_integral_pi_tilted_moving_of_dominated`), the covariance bound
  `MeasureTheory.abs_integral_mul_sub_integral_mul_integral_le`, the
  Cauchy-Schwarz inequality in the environment, the comparison
  `integral_integral_pi_tilted_le_exp_mul_of_abs_sub_le` and the mean value theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped Topology

namespace MeasureTheory

/-- **Derivative of a replica Gibbs average along a segment of energies.** For random energies
`E + s V` with `|E ω a| ≤ A ω`, `|V| ≤ δ` and `exp (2 n A)` integrable (`n = |R|`), and a bounded
observable `Φ ω σ` of the replicas, the derivative of `ν_s(Φ) = 𝔼_ω ⟨Φ⟩_s` at every real `x` is
`𝔼_ω (⟨Φ G⟩_x - ⟨Φ⟩_x ⟨G⟩_x)` with `G(σ) = ∑ᵢ V(σᵢ)`. -/
theorem hasDerivAt_integral_integral_pi_tilted_add_mul {Ω α R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype R] {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure α}
    [IsFiniteMeasure μ] [NeZero μ] {E V : Ω → α → ℝ} (hE : Measurable (uncurry E))
    (hV : Measurable (uncurry V)) {A : Ω → ℝ} (hA : ∀ ω a, |E ω a| ≤ A ω)
    (hAint : Integrable (fun ω => Real.exp (2 * ((Fintype.card R : ℝ) * A ω))) P) {δ : ℝ}
    (hδ : ∀ ω a, |V ω a| ≤ δ) {Φ : Ω → (R → α) → ℝ} (hΦ : Measurable (uncurry Φ)) {C : ℝ}
    (hΦC : ∀ ω σ, |Φ ω σ| ≤ C) (x : ℝ) :
    HasDerivAt (fun s => ∫ ω, ∫ σ, Φ ω σ
        ∂(Measure.pi fun _ : R => μ.tilted fun a => E ω a + s * V ω a) ∂P)
      (∫ ω, ((∫ σ, Φ ω σ * (∑ i, V ω (σ i))
          ∂(Measure.pi fun _ : R => μ.tilted fun a => E ω a + x * V ω a)) -
        (∫ σ, Φ ω σ ∂(Measure.pi fun _ : R => μ.tilted fun a => E ω a + x * V ω a)) *
          ∫ σ, (∑ i, V ω (σ i))
            ∂(Measure.pi fun _ : R => μ.tilted fun a => E ω a + x * V ω a)) ∂P) x := by
  have houter : Integrable (fun ω => Real.exp (2 * ((Fintype.card R : ℝ) *
      (A ω + (|x| + 1) * |δ|))) * |δ|) P := by
    refine ((hAint.const_mul (Real.exp (2 * (Fintype.card R * ((|x| + 1) * |δ|))))).mul_const
      |δ|).congr (ae_of_all _ fun ω => ?_)
    simp only [← Real.exp_add]
    ring_nf
  have h := hasDerivAt_integral_integral_pi_tilted_moving_of_dominated (P := P) (μ := μ)
    (R := R) (E := fun s ω a => E ω a + s * V ω a) (E' := fun _ => V) (t := x)
    (Ioo_mem_nhds (sub_one_lt x) (lt_add_one x))
    (fun r _ => hE.add (hV.const_mul r)) (fun _ _ => hV)
    (A := fun ω => A ω + (|x| + 1) * |δ|) (B := fun _ => |δ|) (b := fun _ => (1 : ℝ))
    (fun r hr ω a => by
      refine (abs_add_le _ _).trans (add_le_add (hA ω a) ?_)
      rw [abs_mul]
      refine mul_le_mul ?_ ((hδ ω a).trans (le_abs_self δ)) (abs_nonneg _) (by positivity)
      have h := abs_lt.2 (⟨by linarith [hr.1], by linarith [hr.2]⟩ : -1 < r - x ∧ r - x < 1)
      linarith [abs_sub_abs_le_abs_sub r x])
    (integrable_const 1) (fun r _ ω a => by simpa using (hδ ω a).trans (le_abs_self δ))
    (fun ω a r _ => by simpa using ((hasDerivAt_id r).mul_const (V ω a)).const_add (E ω a))
    (Ψ := fun _ => Φ) (Ψ' := fun _ _ _ => 0) (fun _ _ => hΦ) (fun _ _ => measurable_const)
    (fun _ _ => hΦC) (b₂ := fun _ => 0) (integrable_zero _ _ _) (fun _ _ ω σ => by simp)
    (fun ω σ r _ => hasDerivAt_const r _) houter
  simpa only [integral_zero, zero_add] using h

/-- The second moment `ν₁(F²)` of a bounded replica observable is at most `e^{2 n δ} ν₀(F²)` when
the two random energies differ by at most `δ`. -/
theorem integrable_and_integral_integral_pi_tilted_sq_le {Ω α R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype R] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    [IsFiniteMeasure μ] [NeZero μ] {E₀ E₁ : Ω → α → ℝ} (hE₀ : Measurable (uncurry E₀))
    (hE₁ : Measurable (uncurry E₁)) {A : Ω → ℝ} (hA : ∀ ω a, |E₀ ω a| ≤ A ω) {δ : ℝ}
    (hδ : ∀ ω a, |E₁ ω a - E₀ ω a| ≤ δ) {F : Ω → (R → α) → ℝ} (hF : Measurable (uncurry F))
    {M : ℝ} (hM : ∀ ω σ, |F ω σ| ≤ M) :
    Integrable (fun ω => ∫ σ, F ω σ ^ 2 ∂(Measure.pi fun _ : R => μ.tilted (E₁ ω))) P ∧
      ∫ ω, ∫ σ, F ω σ ^ 2 ∂(Measure.pi fun _ : R => μ.tilted (E₁ ω)) ∂P ≤
        Real.exp (2 * (Fintype.card R : ℝ) * δ) *
          ∫ ω, ∫ σ, F ω σ ^ 2 ∂(Measure.pi fun _ : R => μ.tilted (E₀ ω)) ∂P := by
  have hM2 (ω σ) : F ω σ ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 (hM ω σ)).1 (abs_le.1 (hM ω σ)).2
  have hF2 : Measurable (uncurry fun ω σ => F ω σ ^ 2) := hF.pow_const 2
  exact ⟨integrable_integral_pi_tilted (μ := μ) hE₁ hF2 (M := M ^ 2) fun ω σ =>
      (abs_of_nonneg (sq_nonneg _)).trans_le (hM2 ω σ),
    integral_integral_pi_tilted_le_exp_mul_of_abs_sub_le (ι := R) (μ := μ) hE₀ hE₁ (B := A)
      (fun ω a => le_of_abs_le (hA ω a)) hδ hF2 (fun _ _ => sq_nonneg _) hM2⟩

/-- **Averaged covariance bound.** If `|Φ| ≤ φ`, the mean over `ω` of the covariance of `Φ ω` and
`G ω` under `ρ ω` is at most the product of the root mean squares of `φ` and `G`. -/
private theorem abs_integral_integral_mul_sub_integral_mul_integral_le {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : Ω → Measure β} [∀ ω, IsProbabilityMeasure (ρ ω)] {Φ φ G : Ω → β → ℝ}
    (hΦ : ∀ ω, AEStronglyMeasurable (Φ ω) (ρ ω)) (hφ : ∀ ω, MemLp (φ ω) 2 (ρ ω))
    (hG : ∀ ω, MemLp (G ω) 2 (ρ ω)) (hΦφ : ∀ ω x, |Φ ω x| ≤ φ ω x)
    (hφi : Integrable (fun ω => ∫ x, φ ω x ^ 2 ∂ρ ω) P)
    (hGi : Integrable (fun ω => ∫ x, G ω x ^ 2 ∂ρ ω) P) :
    |∫ ω, (∫ x, Φ ω x * G ω x ∂ρ ω) - (∫ x, Φ ω x ∂ρ ω) * ∫ x, G ω x ∂ρ ω ∂P| ≤
      √(∫ ω, ∫ x, φ ω x ^ 2 ∂ρ ω ∂P) * √(∫ ω, ∫ x, G ω x ^ 2 ∂ρ ω ∂P) := by
  have h := abs_integral_le_of_ae_abs_le_sqrt_mul_sqrt (A := 1) (B := 0) zero_le_one le_rfl
    hφi hGi (ae_of_all _ fun ω => integral_nonneg fun x => sq_nonneg _)
    (ae_of_all _ fun ω => integral_nonneg fun x => sq_nonneg _) (ae_of_all _ fun ω => by
      rw [one_mul, zero_mul, add_zero]
      exact abs_integral_mul_sub_integral_mul_integral_le (hΦ ω) (hφ ω) (hG ω)
        (ae_of_all _ (hΦφ ω)))
  rwa [one_mul, zero_mul, add_zero] at h

private theorem sqrt_mul_mul_sqrt_mul {e : ℝ} (he : 0 ≤ e) (x y : ℝ) :
    √(e * x) * √(e * y) = e * √x * √y := by
  rw [Real.sqrt_mul he, Real.sqrt_mul he]
  linear_combination √x * √y * Real.mul_self_sqrt he

/-- **Segment bound for environment-averaged replica Gibbs averages: (5.76) up to the model.**
Let `E₀, E₁` be jointly measurable random energies on a finite nonzero base measure `μ`, with
`|E₀ ω a| ≤ A ω` and `|E₁ - E₀| ≤ δ`, and `exp (2 n A)` integrable for `n = |R|`. For a
jointly measurable replica observable `Φ`, dominated by a measurable `φ` that is bounded above,
`|ν₁(Φ) - ν₀(Φ)| ≤ e^{2 n δ} ν₀(φ²)^{1/2} ν₀(G²)^{1/2}`, `G(σ) = ∑ᵢ (E₁ - E₀)(σᵢ)`,
where `ν_i(F) = 𝔼_ω ∫ F ω σ d(μ.tilted (E_i ω))^{⊗R}`.
Proof: `s ↦ ν_s(Φ)` for `E_s = E₀ + s (E₁ - E₀)` has derivative `𝔼_ω (⟨Φ G⟩_s - ⟨Φ⟩_s ⟨G⟩_s)`;
bound it with the covariance bound and Cauchy-Schwarz in `ω`, compare `ν_s(φ²)`, `ν_s(G²)` with
`ν₀` by `integral_integral_pi_tilted_le_exp_mul_of_abs_sub_le`, and apply the mean value
theorem on `[0, 1]`. -/
theorem abs_integral_integral_pi_tilted_sub_le_of_segment {Ω α R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype R] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    [IsFiniteMeasure μ] [NeZero μ] {E₀ E₁ : Ω → α → ℝ} (hE₀ : Measurable (uncurry E₀))
    (hE₁ : Measurable (uncurry E₁)) {A : Ω → ℝ} (hA₀ : ∀ ω a, |E₀ ω a| ≤ A ω)
    (hAint : Integrable (fun ω => Real.exp (2 * ((Fintype.card R : ℝ) * A ω))) P) {δ : ℝ}
    (hδ : ∀ ω a, |E₁ ω a - E₀ ω a| ≤ δ) {Φ φ : Ω → (R → α) → ℝ} (hΦ : Measurable (uncurry Φ))
    (hφ : Measurable (uncurry φ)) (hΦφ : ∀ ω σ, |Φ ω σ| ≤ φ ω σ) {C : ℝ}
    (hφb : ∀ ω σ, φ ω σ ≤ C) :
    |(∫ ω, ∫ σ, Φ ω σ ∂(Measure.pi fun _ : R => μ.tilted (E₁ ω)) ∂P) -
        ∫ ω, ∫ σ, Φ ω σ ∂(Measure.pi fun _ : R => μ.tilted (E₀ ω)) ∂P| ≤
      Real.exp (2 * (Fintype.card R : ℝ) * δ) *
        √(∫ ω, ∫ σ, φ ω σ ^ 2 ∂(Measure.pi fun _ : R => μ.tilted (E₀ ω)) ∂P) *
        √(∫ ω, ∫ σ, (∑ i, (E₁ ω (σ i) - E₀ ω (σ i))) ^ 2
          ∂(Measure.pi fun _ : R => μ.tilted (E₀ ω)) ∂P) := by
  obtain ⟨V, hV⟩ : ∃ V : Ω → α → ℝ, ∀ ω a, V ω a = E₁ ω a - E₀ ω a := ⟨_, fun _ _ => rfl⟩
  have hVm : Measurable (uncurry V) := by
    rw [show V = fun ω a => E₁ ω a - E₀ ω a from funext₂ hV]
    exact hE₁.sub hE₀
  simp only [← hV] at hδ ⊢
  obtain ⟨G, hG⟩ : ∃ G : Ω → (R → α) → ℝ, ∀ ω σ, G ω σ = ∑ i, V ω (σ i) := ⟨_, fun _ _ => rfl⟩
  have hGm : Measurable (uncurry G) := by
    rw [show G = fun ω σ => ∑ i, V ω (σ i) from funext₂ hG]
    exact Finset.measurable_sum _ fun i _ => hVm.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hGb (ω σ) : |G ω σ| ≤ (Fintype.card R : ℝ) * δ := by
    rw [hG]
    exact Finset.abs_sum_le_card_mul_of_abs_le _ fun i => hδ ω (σ i)
  have hφC (ω σ) : |φ ω σ| ≤ C := by
    rw [abs_of_nonneg ((abs_nonneg _).trans (hΦφ ω σ))]
    exact hφb ω σ
  have h01 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun x _ => (hasDerivAt_integral_integral_pi_tilted_add_mul (P := P) (μ := μ) hE₀ hVm hA₀
      hAint hδ hΦ (fun ω σ => (hΦφ ω σ).trans (hφb ω σ)) x).hasDerivWithinAt)
    (C := Real.exp (2 * (Fintype.card R : ℝ) * δ) *
      √(∫ ω, ∫ σ, φ ω σ ^ 2 ∂(Measure.pi fun _ : R => μ.tilted (E₀ ω)) ∂P) *
      √(∫ ω, ∫ σ, G ω σ ^ 2 ∂(Measure.pi fun _ : R => μ.tilted (E₀ ω)) ∂P)) fun x hx => ?_
  · simpa only [hV, zero_mul, add_zero, one_mul, add_sub_cancel, hG, Real.norm_eq_abs] using h01
  -- the energy `Es = E₀ + x V` at the point `x` of the segment
  obtain ⟨Es, hEs⟩ : ∃ Es : Ω → α → ℝ, ∀ ω a, Es ω a = E₀ ω a + x * V ω a := ⟨_, fun _ _ => rfl⟩
  have hEsm : Measurable (uncurry Es) := by
    rw [show Es = fun ω a => E₀ ω a + x * V ω a from funext₂ hEs]
    exact hE₀.add (hVm.const_mul x)
  have hEsδ (ω a) : |Es ω a - E₀ ω a| ≤ δ := by
    rw [hEs, add_sub_cancel_left, abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx.2.le).trans (hδ ω a)
  have hprob (ω : Ω) : IsProbabilityMeasure (μ.tilted (Es ω)) :=
    isProbabilityMeasure_tilted_of_ae_le (C := A ω + δ) hEsm.of_uncurry_left.aemeasurable
      (ae_of_all _ fun a => by linarith [(abs_le.1 (hEsδ ω a)).2, (abs_le.1 (hA₀ ω a)).2])
  simp only [← hEs, ← hG]
  -- second moments under `Es` are at most `exp (2 n δ)` times those under `E₀`
  have hsq {F : Ω → (R → α) → ℝ} (hF : Measurable (uncurry F)) {M : ℝ} (hM : ∀ ω σ, |F ω σ| ≤ M) :=
    integrable_and_integral_integral_pi_tilted_sq_le (P := P) (μ := μ) hE₀ hEsm hA₀ hEsδ hF hM
  obtain ⟨hφi, hφle⟩ := hsq hφ hφC
  obtain ⟨hGi, hGle⟩ := hsq hGm hGb
  -- the covariance bound in the replicas and Cauchy-Schwarz in the environment
  refine (abs_integral_integral_mul_sub_integral_mul_integral_le
    (ρ := fun ω => Measure.pi fun _ : R => μ.tilted (Es ω))
    (fun ω => hΦ.of_uncurry_left.aestronglyMeasurable)
    (fun ω => .of_bound hφ.of_uncurry_left.aestronglyMeasurable C (ae_of_all _ (hφC ω)))
    (fun ω => .of_bound hGm.of_uncurry_left.aestronglyMeasurable _ (ae_of_all _ (hGb ω)))
    hΦφ hφi hGi).trans ((mul_le_mul (Real.sqrt_le_sqrt hφle) (Real.sqrt_le_sqrt hGle)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      (sqrt_mul_mul_sqrt_mul (Real.exp_pos _).le _ _))

end MeasureTheory
