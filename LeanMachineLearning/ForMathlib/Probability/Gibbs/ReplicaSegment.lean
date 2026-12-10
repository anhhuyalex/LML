/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CauchySchwarz
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ExpectedTilted
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaComparison

/-!
# Environment-averaged replica Gibbs averages along a segment of energies

Model-free core of the bound (5.76) in Talagrand's proof of Proposition 5.5.1. Two random
energies `E₀, E₁ : Ω → α → ℝ` differing by at most `δ` are joined by the segment
`E_s = E₀ + s (E₁ - E₀)`. For an observable `Φ(ω, σ)` of `n = |R|` replicas dominated by `φ`,
the change of the disorder average of its replica Gibbs average between the two ends is
controlled by two second moments under the base energy `E₀`.

* `MeasureTheory.abs_integral_mul_sub_integral_mul_integral_le`: the covariance bound
  `|⟨ΦG⟩ - ⟨Φ⟩⟨G⟩| ≤ 2 ⟨φ²⟩^{1/2} ⟨G²⟩^{1/2}` under a probability measure;
* `MeasureTheory.abs_integral_integral_pi_tilted_sub_le_of_segment`: the segment bound
  `|ν₁(Φ) - ν₀(Φ)| ≤ 2 e^{2 n δ} ν₀(φ²)^{1/2} ν₀(G²)^{1/2}` with
  `G(σ) = ∑ᵢ (E₁ - E₀)(σᵢ)`, from the derivative of `s ↦ ν_s(Φ)`
  (`hasDerivAt_integral_integral_pi_tilted_moving_of_dominated`), the covariance bound, the
  Cauchy-Schwarz inequality in the environment, the comparison
  `integral_integral_pi_tilted_le_exp_mul_of_abs_sub_le` and the mean value theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped Topology

namespace MeasureTheory

/-- **Covariance bound under a probability measure.** For measurable `Φ, G` with
`|Φ| ≤ φ ≤ C` and `|G| ≤ K`,
`|∫ Φ G - (∫ Φ)(∫ G)| ≤ 2 (∫ φ²)^{1/2} (∫ G²)^{1/2}`. -/
theorem abs_integral_mul_sub_integral_mul_integral_le {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [IsProbabilityMeasure ν] {Φ φ G : β → ℝ} (hΦ : Measurable Φ)
    (hφ : Measurable φ) (hG : Measurable G) (hΦφ : ∀ x, |Φ x| ≤ φ x) {C K : ℝ}
    (hφb : ∀ x, φ x ≤ C) (hGb : ∀ x, |G x| ≤ K) :
    |(∫ x, Φ x * G x ∂ν) - (∫ x, Φ x ∂ν) * ∫ x, G x ∂ν| ≤
      2 * √(∫ x, φ x ^ 2 ∂ν) * √(∫ x, G x ^ 2 ∂ν) := by
  have hφ2 : MemLp φ 2 ν := MemLp.of_bound hφ.aestronglyMeasurable |C|
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans (hΦφ x))]
      exact (hφb x).trans (le_abs_self C))
  have hΦ2 : MemLp Φ 2 ν := MemLp.of_bound hΦ.aestronglyMeasurable |C|
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact (hΦφ x).trans ((hφb x).trans (le_abs_self C)))
  have hG2 : MemLp G 2 ν := MemLp.of_bound hG.aestronglyMeasurable |K|
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact (hGb x).trans (le_abs_self K))
  have hΦsq : ∫ x, Φ x ^ 2 ∂ν ≤ ∫ x, φ x ^ 2 ∂ν :=
    integral_mono hΦ2.integrable_sq hφ2.integrable_sq fun x => by
      rw [← sq_abs (Φ x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hΦφ x) 2
  have hα0 : 0 ≤ ∫ x, φ x ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hβ0 : 0 ≤ ∫ x, G x ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hΦb : ∫ x, Φ x ^ 2 ∂ν ≤ √(∫ x, φ x ^ 2 ∂ν) ^ 2 := by
    rw [Real.sq_sqrt hα0]; exact hΦsq
  have hGb' : ∫ x, G x ^ 2 ∂ν ≤ √(∫ x, G x ^ 2 ∂ν) ^ 2 := by
    rw [Real.sq_sqrt hβ0]
  have hone : MemLp (fun _ : β => (1 : ℝ)) 2 ν := memLp_const 1
  have h1 := abs_integral_mul_le_of_integral_sq_le hΦ2 hG2 (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) hΦb hGb'
  have h2 := abs_integral_mul_le_of_integral_sq_le hΦ2 hone (Real.sqrt_nonneg _) zero_le_one
    hΦb (by simp)
  have h3 := abs_integral_mul_le_of_integral_sq_le hG2 hone (Real.sqrt_nonneg _) zero_le_one
    hGb' (by simp)
  simp only [mul_one] at h2 h3
  calc _ ≤ |∫ x, Φ x * G x ∂ν| + |(∫ x, Φ x ∂ν) * ∫ x, G x ∂ν| := abs_sub _ _
    _ ≤ √(∫ x, φ x ^ 2 ∂ν) * √(∫ x, G x ^ 2 ∂ν) +
        √(∫ x, φ x ^ 2 ∂ν) * √(∫ x, G x ^ 2 ∂ν) := by
        rw [abs_mul]
        exact add_le_add h1 (mul_le_mul h2 h3 (abs_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by ring

/-- **Segment bound for environment-averaged replica Gibbs averages: (5.76) up to the model.**
Let `E₀, E₁` be jointly measurable random energies on a finite nonzero base measure `μ`, with
`|E_i ω a| ≤ A ω` and `|E₁ - E₀| ≤ δ`, and `exp (2 n A)` integrable for `n = |R|`. For a
jointly measurable replica observable `Φ`, dominated by a measurable `φ` that is bounded above,
`|ν₁(Φ) - ν₀(Φ)| ≤ 2 e^{2 n δ} ν₀(φ²)^{1/2} ν₀(G²)^{1/2}`, `G(σ) = ∑ᵢ (E₁ - E₀)(σᵢ)`,
where `ν_i(F) = 𝔼_ω ∫ F ω σ d(μ.tilted (E_i ω))^{⊗R}`.
Proof: `s ↦ ν_s(Φ)` for `E_s = E₀ + s (E₁ - E₀)` has derivative `𝔼_ω (⟨Φ G⟩_s - ⟨Φ⟩_s ⟨G⟩_s)`;
bound it with the covariance bound and Cauchy-Schwarz in `ω`, compare `ν_s(φ²)`, `ν_s(G²)` with
`ν₀` by `integral_integral_pi_tilted_le_exp_mul_of_abs_sub_le`, and apply the mean value
theorem on `[0, 1]`. -/
theorem abs_integral_integral_pi_tilted_sub_le_of_segment {Ω α R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype R] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    [IsFiniteMeasure μ] [NeZero μ] {E₀ E₁ : Ω → α → ℝ} (hE₀ : Measurable (uncurry E₀))
    (hE₁ : Measurable (uncurry E₁)) {A : Ω → ℝ} (hA₀ : ∀ ω a, |E₀ ω a| ≤ A ω)
    (hA₁ : ∀ ω a, |E₁ ω a| ≤ A ω)
    (hAint : Integrable (fun ω => Real.exp (2 * ((Fintype.card R : ℝ) * A ω))) P) {δ : ℝ}
    (hδ : ∀ ω a, |E₁ ω a - E₀ ω a| ≤ δ) {Φ φ : Ω → (R → α) → ℝ} (hΦ : Measurable (uncurry Φ))
    (hφ : Measurable (uncurry φ)) (hΦφ : ∀ ω σ, |Φ ω σ| ≤ φ ω σ) {C : ℝ}
    (hφb : ∀ ω σ, φ ω σ ≤ C) :
    |(∫ ω, ∫ σ, Φ ω σ ∂(Measure.pi fun _ : R => μ.tilted (E₁ ω)) ∂P) -
        ∫ ω, ∫ σ, Φ ω σ ∂(Measure.pi fun _ : R => μ.tilted (E₀ ω)) ∂P| ≤
      2 * Real.exp (2 * (Fintype.card R : ℝ) * δ) *
        √(∫ ω, ∫ σ, φ ω σ ^ 2 ∂(Measure.pi fun _ : R => μ.tilted (E₀ ω)) ∂P) *
        √(∫ ω, ∫ σ, (∑ i, (E₁ ω (σ i) - E₀ ω (σ i))) ^ 2
          ∂(Measure.pi fun _ : R => μ.tilted (E₀ ω)) ∂P) := by
  -- the segment of energies
  obtain ⟨Es, hEs⟩ : ∃ Es : ℝ → Ω → α → ℝ,
      ∀ s ω a, Es s ω a = E₀ ω a + s * (E₁ ω a - E₀ ω a) := ⟨_, fun _ _ _ => rfl⟩
  have hEs0 : Es 0 = E₀ := funext fun ω => funext fun a => by rw [hEs]; ring
  have hEs1 : Es 1 = E₁ := funext fun ω => funext fun a => by rw [hEs]; ring
  have hEsm (s : ℝ) : Measurable (uncurry (Es s)) := by
    have : uncurry (Es s) = fun p : Ω × α =>
        E₀ p.1 p.2 + s * (E₁ p.1 p.2 - E₀ p.1 p.2) := funext fun p => hEs s p.1 p.2
    rw [this]
    exact hE₀.add (measurable_const.mul (hE₁.sub hE₀))
  have hE'm : Measurable (uncurry fun (ω : Ω) (a : α) => E₁ ω a - E₀ ω a) := hE₁.sub hE₀
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ∀ s, ψ s =
      ∫ ω, ∫ σ, Φ ω σ ∂(Measure.pi fun _ : R => μ.tilted (Es s ω)) ∂P := ⟨_, fun _ => rfl⟩
  have hψ0 : ψ 0 = ∫ ω, ∫ σ, Φ ω σ ∂(Measure.pi fun _ : R => μ.tilted (E₀ ω)) ∂P := by
    rw [hψ, hEs0]
  have hψ1 : ψ 1 = ∫ ω, ∫ σ, Φ ω σ ∂(Measure.pi fun _ : R => μ.tilted (E₁ ω)) ∂P := by
    rw [hψ, hEs1]
  -- the derivative of `ψ`
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, ∀ s, D s = ∫ ω,
      ((∫ σ, Φ ω σ * (∑ i, (E₁ ω (σ i) - E₀ ω (σ i)))
          ∂(Measure.pi fun _ : R => μ.tilted (Es s ω))) -
        (∫ σ, Φ ω σ ∂(Measure.pi fun _ : R => μ.tilted (Es s ω))) *
          ∫ σ, (∑ i, (E₁ ω (σ i) - E₀ ω (σ i)))
            ∂(Measure.pi fun _ : R => μ.tilted (Es s ω))) ∂P := ⟨_, fun _ => rfl⟩
  have hder : ∀ x ∈ Set.Ioo (-1 : ℝ) 2, HasDerivAt ψ (D x) x := by
    intro x hx
    have hs : Set.Ioo (-1 : ℝ) 2 ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
    have hb1 : Integrable (fun _ : α => (1 : ℝ)) μ := integrable_const 1
    have hb2 : Integrable (fun _ : R → α => (0 : ℝ)) (Measure.pi fun _ : R => μ) :=
      integrable_zero _ _ _
    have houter : Integrable (fun ω => Real.exp (2 * ((Fintype.card R : ℝ) *
        (A ω + 2 * |δ|))) * |δ|) P := by
      refine (hAint.const_mul (Real.exp (4 * (Fintype.card R : ℝ) * |δ|) * |δ|)).congr
        (ae_of_all _ fun ω => ?_)
      simp only
      have he : Real.exp (2 * ((Fintype.card R : ℝ) * (A ω + 2 * |δ|))) =
          Real.exp (4 * (Fintype.card R : ℝ) * |δ|) *
            Real.exp (2 * ((Fintype.card R : ℝ) * A ω)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he]; ring
    have h := hasDerivAt_integral_integral_pi_tilted_moving_of_dominated (P := P) (μ := μ)
      (R := R) (E := Es) (E' := fun _ ω a => E₁ ω a - E₀ ω a) (t := x) hs
      (fun r _ => hEsm r) (fun _ _ => hE'm) (A := fun ω => A ω + 2 * |δ|)
      (B := fun _ => |δ|) (b := fun _ => (1 : ℝ))
      (fun r hr ω a => by
        rw [hEs]
        have hr' : |r| ≤ 2 := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
        calc |E₀ ω a + r * (E₁ ω a - E₀ ω a)| ≤ |E₀ ω a| + |r| * |E₁ ω a - E₀ ω a| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul]
          _ ≤ A ω + 2 * |δ| := by
              refine add_le_add (hA₀ ω a) ?_
              exact mul_le_mul hr' ((hδ ω a).trans (le_abs_self δ)) (abs_nonneg _)
                (by norm_num))
      hb1 (fun r _ ω a => by simpa using (hδ ω a).trans (le_abs_self δ))
      (fun ω a r _ => by
        simp only [hEs]
        exact (((hasDerivAt_id r).mul_const _).const_add _).congr_deriv (by simp))
      (Ψ := fun _ ω σ => Φ ω σ) (Ψ' := fun _ _ _ => 0) (fun _ _ => hΦ) (fun _ _ => measurable_const)
      (C := |C|)
      (fun _ _ ω σ => (hΦφ ω σ).trans ((hφb ω σ).trans (le_abs_self C)))
      (b₂ := fun _ => 0) hb2 (fun _ _ ω σ => by simp)
      (fun ω σ r _ => hasDerivAt_const r _) houter
    have hψf : ψ = fun s => ∫ ω, ∫ σ, Φ ω σ ∂(Measure.pi fun _ : R => μ.tilted (Es s ω)) ∂P :=
      funext hψ
    rw [hψf, hD]
    simpa only [integral_zero, zero_add] using h
  -- the mean value theorem on `[0, 1]`
  have hIoo : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ∈ Set.Ioo (-1 : ℝ) 2 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont : ContinuousOn ψ (Set.Icc 0 1) := fun x hx =>
    (hder x (hIoo x hx)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hcD⟩ := exists_hasDerivAt_eq_slope ψ D zero_lt_one hcont
    (fun x hx => hder x (hIoo x ⟨hx.1.le, hx.2.le⟩))
  have hψdiff : ψ 1 - ψ 0 = D c := by rw [hcD]; ring
  rw [← hψ0, ← hψ1, hψdiff]
  obtain ⟨hc0, hc1⟩ := hc
  -- properties of the energy `E_c`
  have hEcA : ∀ ω a, |Es c ω a| ≤ A ω := fun ω a => by
    rw [hEs]
    have h1 := abs_le.1 (hA₀ ω a)
    have h2 := abs_le.1 (hA₁ ω a)
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 hc1.le) (sub_nonneg.2 (neg_le_iff_add_nonneg.1 h1.1)),
        mul_nonneg hc0.le (sub_nonneg.2 (neg_le_iff_add_nonneg.1 h2.1))]
    · nlinarith [mul_nonneg (sub_nonneg.2 hc1.le) (sub_nonneg.2 h1.2),
        mul_nonneg hc0.le (sub_nonneg.2 h2.2)]
  have hEcδ : ∀ ω a, |Es c ω a - E₀ ω a| ≤ δ := fun ω a => by
    rw [hEs, add_sub_cancel_left, abs_mul, abs_of_pos hc0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1.le).trans (hδ ω a)
  have hprob (ω : Ω) : IsProbabilityMeasure (μ.tilted (Es c ω)) :=
    isProbabilityMeasure_tilted_of_ae_le (C := A ω) (hEsm c).of_uncurry_left.aemeasurable
      (ae_of_all _ fun a => le_of_abs_le (hEcA ω a))
  -- the energy speed `G` and its bounds
  obtain ⟨G, hG⟩ : ∃ G : Ω → (R → α) → ℝ, ∀ ω σ, G ω σ = ∑ i, (E₁ ω (σ i) - E₀ ω (σ i)) :=
    ⟨_, fun _ _ => rfl⟩
  have hGm : Measurable (uncurry G) := by
    have : uncurry G = fun p : Ω × (R → α) => ∑ i, (E₁ p.1 (p.2 i) - E₀ p.1 (p.2 i)) :=
      funext fun p => hG p.1 p.2
    rw [this]
    exact Finset.measurable_sum _ fun i _ => (hE₁.sub hE₀).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hGb : ∀ ω σ, |G ω σ| ≤ (Fintype.card R : ℝ) * δ := fun ω σ => by
    rw [hG]
    exact Finset.abs_sum_le_card_mul_of_abs_le _ fun i => hδ ω (σ i)
  have hφ0 : ∀ ω σ, 0 ≤ φ ω σ := fun ω σ => (abs_nonneg _).trans (hΦφ ω σ)
  have hφ2b : ∀ ω σ, φ ω σ ^ 2 ≤ |C| ^ 2 := fun ω σ =>
    pow_le_pow_left₀ (hφ0 ω σ) ((hφb ω σ).trans (le_abs_self C)) 2
  have hG2b : ∀ ω σ, G ω σ ^ 2 ≤ ((Fintype.card R : ℝ) * δ) ^ 2 := fun ω σ => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hGb ω σ) 2
  have hφ2m : Measurable (uncurry fun ω σ => φ ω σ ^ 2) := hφ.pow_const 2
  have hG2m : Measurable (uncurry fun ω σ => G ω σ ^ 2) := hGm.pow_const 2
  -- the two second moments under `E_c`
  obtain ⟨a, ha⟩ : ∃ a : Ω → ℝ, ∀ ω,
      a ω = ∫ σ, φ ω σ ^ 2 ∂(Measure.pi fun _ : R => μ.tilted (Es c ω)) := ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Ω → ℝ, ∀ ω,
      b ω = ∫ σ, G ω σ ^ 2 ∂(Measure.pi fun _ : R => μ.tilted (Es c ω)) := ⟨_, fun _ => rfl⟩
  have ha0 : ∀ ω, 0 ≤ a ω := fun ω => by rw [ha]; exact integral_nonneg fun _ => sq_nonneg _
  have hb0 : ∀ ω, 0 ≤ b ω := fun ω => by rw [hb]; exact integral_nonneg fun _ => sq_nonneg _
  have ham : Measurable a := by
    have : a = fun ω => ∫ σ, φ ω σ ^ 2 ∂(Measure.pi fun _ : R => μ.tilted (Es c ω)) :=
      funext ha
    rw [this]
    exact measurable_integral_pi_tilted (hEsm c) hφ2m
  have hbm : Measurable b := by
    have : b = fun ω => ∫ σ, G ω σ ^ 2 ∂(Measure.pi fun _ : R => μ.tilted (Es c ω)) :=
      funext hb
    rw [this]
    exact measurable_integral_pi_tilted (hEsm c) hG2m
  have hai : Integrable a P := by
    have : a = fun ω => ∫ σ, φ ω σ ^ 2 ∂(Measure.pi fun _ : R => μ.tilted (Es c ω)) :=
      funext ha
    rw [this]
    exact integrable_integral_pi_tilted_of_norm_le (μ := μ) (hEsm c) hφ2m.stronglyMeasurable
      (M := |C| ^ 2) fun ω σ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hφ2b ω σ
  have hbi : Integrable b P := by
    have : b = fun ω => ∫ σ, G ω σ ^ 2 ∂(Measure.pi fun _ : R => μ.tilted (Es c ω)) :=
      funext hb
    rw [this]
    exact integrable_integral_pi_tilted_of_norm_le (μ := μ) (hEsm c) hG2m.stronglyMeasurable
      (M := ((Fintype.card R : ℝ) * δ) ^ 2) fun ω σ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hG2b ω σ
  have hsa : MemLp (fun ω => √(a ω)) 2 P :=
    (memLp_two_iff_integrable_sq ham.sqrt.aestronglyMeasurable).2
      (hai.congr (ae_of_all _ fun ω => (Real.sq_sqrt (ha0 ω)).symm))
  have hsb : MemLp (fun ω => √(b ω)) 2 P :=
    (memLp_two_iff_integrable_sq hbm.sqrt.aestronglyMeasurable).2
      (hbi.congr (ae_of_all _ fun ω => (Real.sq_sqrt (hb0 ω)).symm))
  -- the pointwise bound on the integrand of the derivative
  have hpt : ∀ ω, |(∫ σ, Φ ω σ * G ω σ ∂(Measure.pi fun _ : R => μ.tilted (Es c ω))) -
      (∫ σ, Φ ω σ ∂(Measure.pi fun _ : R => μ.tilted (Es c ω))) *
        ∫ σ, G ω σ ∂(Measure.pi fun _ : R => μ.tilted (Es c ω))| ≤
      2 * (√(a ω) * √(b ω)) := fun ω => by
    have := hprob ω
    have := abs_integral_mul_sub_integral_mul_integral_le
      (ν := Measure.pi fun _ : R => μ.tilted (Es c ω)) hΦ.of_uncurry_left hφ.of_uncurry_left
      hGm.of_uncurry_left (hΦφ ω) (hφb ω) (hGb ω)
    rw [ha, hb]
    linarith
  -- Cauchy-Schwarz in the environment
  have hCS : ∫ ω, √(a ω) * √(b ω) ∂P ≤ √(∫ ω, a ω ∂P) * √(∫ ω, b ω ∂P) := by
    have h := abs_integral_mul_le_of_integral_sq_le hsa hsb
      (α := √(∫ ω, a ω ∂P)) (γ := √(∫ ω, b ω ∂P)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (by
        rw [Real.sq_sqrt (integral_nonneg ha0)]
        exact (integral_congr_ae (ae_of_all _ fun ω => Real.sq_sqrt (ha0 ω))).le)
      (by
        rw [Real.sq_sqrt (integral_nonneg hb0)]
        exact (integral_congr_ae (ae_of_all _ fun ω => Real.sq_sqrt (hb0 ω))).le)
    exact (le_abs_self _).trans h
  have hDc : |D c| ≤ 2 * (√(∫ ω, a ω ∂P) * √(∫ ω, b ω ∂P)) := by
    rw [hD c]
    simp only [← hG]
    refine abs_integral_le_integral_abs.trans ?_
    calc _ ≤ ∫ ω, 2 * (√(a ω) * √(b ω)) ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _)
            ((hsa.integrable_mul hsb).const_mul 2) (ae_of_all _ hpt)
      _ = 2 * ∫ ω, √(a ω) * √(b ω) ∂P := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hCS (by norm_num)
  -- comparison of the second moments with those under `E₀`
  have hcmp {F : Ω → (R → α) → ℝ} (hFm : Measurable (uncurry F)) (hF0 : ∀ ω σ, 0 ≤ F ω σ)
      {M : ℝ} (hFb : ∀ ω σ, F ω σ ≤ M) :
      ∫ ω, ∫ σ, F ω σ ∂(Measure.pi fun _ : R => μ.tilted (Es c ω)) ∂P ≤
        Real.exp (2 * (Fintype.card R : ℝ) * δ) *
          ∫ ω, ∫ σ, F ω σ ∂(Measure.pi fun _ : R => μ.tilted (E₀ ω)) ∂P :=
    integral_integral_pi_tilted_le_exp_mul_of_abs_sub_le (ι := R) (μ := μ) hE₀ (hEsm c)
      (B := A) (fun ω a => le_of_abs_le (hA₀ ω a)) (fun ω a => le_of_abs_le (hEcA ω a)) hEcδ
      hFm hF0 hFb
  have hca : ∫ ω, a ω ∂P ≤ Real.exp (2 * (Fintype.card R : ℝ) * δ) *
      ∫ ω, ∫ σ, φ ω σ ^ 2 ∂(Measure.pi fun _ : R => μ.tilted (E₀ ω)) ∂P := by
    simp only [ha]
    exact hcmp hφ2m (fun ω σ => sq_nonneg _) hφ2b
  have hcb' : ∫ ω, b ω ∂P ≤ Real.exp (2 * (Fintype.card R : ℝ) * δ) *
      ∫ ω, ∫ σ, G ω σ ^ 2 ∂(Measure.pi fun _ : R => μ.tilted (E₀ ω)) ∂P := by
    simp only [hb]
    exact hcmp hG2m (fun ω σ => sq_nonneg _) hG2b
  have hcb : ∫ ω, b ω ∂P ≤ Real.exp (2 * (Fintype.card R : ℝ) * δ) *
      ∫ ω, ∫ σ, (∑ i, (E₁ ω (σ i) - E₀ ω (σ i))) ^ 2
        ∂(Measure.pi fun _ : R => μ.tilted (E₀ ω)) ∂P := by
    simpa only [hG] using hcb'
  have he : 0 < Real.exp (2 * (Fintype.card R : ℝ) * δ) := Real.exp_pos _
  have hfin : ∀ Ia Ib : ℝ, 2 * (√(Real.exp (2 * (Fintype.card R : ℝ) * δ) * Ia) *
      √(Real.exp (2 * (Fintype.card R : ℝ) * δ) * Ib)) =
      2 * Real.exp (2 * (Fintype.card R : ℝ) * δ) * √Ia * √Ib := fun Ia Ib => by
    rw [Real.sqrt_mul he.le, Real.sqrt_mul he.le]
    have := Real.mul_self_sqrt he.le
    calc _ = 2 * (√(Real.exp (2 * (Fintype.card R : ℝ) * δ)) *
            √(Real.exp (2 * (Fintype.card R : ℝ) * δ))) * √Ia * √Ib := by ring
      _ = _ := by rw [this]
  calc |D c| ≤ 2 * (√(∫ ω, a ω ∂P) * √(∫ ω, b ω ∂P)) := hDc
    _ ≤ 2 * (√(Real.exp (2 * (Fintype.card R : ℝ) * δ) *
          ∫ ω, ∫ σ, φ ω σ ^ 2 ∂(Measure.pi fun _ : R => μ.tilted (E₀ ω)) ∂P) *
        √(Real.exp (2 * (Fintype.card R : ℝ) * δ) *
          ∫ ω, ∫ σ, (∑ i, (E₁ ω (σ i) - E₀ ω (σ i))) ^ 2
            ∂(Measure.pi fun _ : R => μ.tilted (E₀ ω)) ∂P)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hca) (Real.sqrt_le_sqrt hcb)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
    _ = _ := hfin _ _

end MeasureTheory
