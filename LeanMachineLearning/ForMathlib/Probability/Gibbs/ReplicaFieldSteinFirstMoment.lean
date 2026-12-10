/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFieldStein
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiUnique
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PiFinMul
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted

/-!
# Gaussian integration by parts for a first moment of a Gibbs average

Let `ν_ω = μ.tilted (E ω)` be a Gibbs law whose energy `E ω a` moves along a Gaussian coordinate
with slope `b(a) v₁(ω, a)` (the speed `v₁` moving at slope `b v₂`). Stein's lemma in that
coordinate gives, for a one-replica observable `β v₁`,
`𝔼[c ⟨β v₁⟩] = 𝔼[⟨β b (v₂ + v₁²)⟩ - ⟨β v₁⟩⟨b v₁⟩]`
(`ProbabilityTheory.IsStdGaussianCoord.integral_mul_integral_tilted_mul`), and in a coordinate `d`
of the base law, the replica-free analogue
`⟨d β v₁⟩ = ⟨β b (v₂ + v₁²)⟩` (`IsStdGaussianCoord.integral_tilted_mul_mul`).

## Main declarations

* `ProbabilityTheory.integral_integral_coord_sum_tilted_eq`: for a speed
  `h = ∑_j β_j c_j + β_d d` that is a combination of quenched coordinates `c_j` and one base
  coordinate `d`, with zero covariance of the field and its speed
  (`∑_j b_j β_j + b_d β_d = 0`), `𝔼 ⟨h v₁⟩ = - 𝔼 ⟨(∑_j β_j(τ¹) b_j(τ²)) v₁(τ¹) v₁(τ²)⟩`, the
  right-hand side being a two-replica average; and the integrability of `ω ↦ ⟨h v₁⟩`.
  The same-replica terms cancel exactly, with no heuristic principle.
-/

@[expose] public section

open MeasureTheory Function Finset

namespace ProbabilityTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- **Stein in a quenched coordinate, first moment.** Let `c` be a standard Gaussian coordinate
of the disorder `P` along the lines `upd ω ·`, along which the energy has slope `b v₁` and the speed
`v₁` has slope `b v₂`. Then `𝔼[c ⟨β v₁⟩] = 𝔼[⟨β b (v₂ + v₁²)⟩ - ⟨β v₁⟩ ⟨b v₁⟩]`. -/
theorem IsStdGaussianCoord.integral_mul_integral_tilted_mul {μ : Measure α} [IsFiniteMeasure μ]
    [NeZero μ] {P : Measure Ω} [IsFiniteMeasure P] {c : Ω → ℝ} {upd : Ω → ℝ → Ω}
    (hP : IsStdGaussianCoord P c upd) (hc : Integrable c P) (hupd : ∀ ω, upd ω (c ω) = ω)
    {E v₁ v₂ : Ω → α → ℝ} {b β : α → ℝ} (hE : Measurable (uncurry E))
    (hv₁ : Measurable (uncurry v₁)) (hv₂ : Measurable (uncurry v₂)) (hb : Measurable b)
    (hβ : Measurable β) (hEb : ∀ ω, ∃ B, ∀ r a, E (upd ω r) a ≤ B) {D₁ D₂ Bb Bβ : ℝ}
    (hv₁b : ∀ ω a, |v₁ ω a| ≤ D₁) (hv₂b : ∀ ω a, |v₂ ω a| ≤ D₂) (hbb : ∀ a, |b a| ≤ Bb)
    (hββ : ∀ a, |β a| ≤ Bβ)
    (hEd : ∀ ω a r, HasDerivAt (fun q => E (upd ω q) a) (b a * v₁ (upd ω r) a) r)
    (hv₁d : ∀ ω a r, HasDerivAt (fun q => v₁ (upd ω q) a) (b a * v₂ (upd ω r) a) r) :
    ∫ ω, c ω * ∫ a, β a * v₁ ω a ∂μ.tilted (E ω) ∂P =
      ∫ ω, ((∫ a, β a * b a * (v₂ ω a + v₁ ω a * v₁ ω a) ∂μ.tilted (E ω)) -
        (∫ a, β a * v₁ ω a ∂μ.tilted (E ω)) * ∫ a, b a * v₁ ω a ∂μ.tilted (E ω)) ∂P := by
  have hmul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have h := hP.integral_mul_integral_pi_tilted (R := Unit) (μ := μ) hc hupd hE
    (E' := fun ω a => b a * v₁ ω a) (by fun_prop) hEb (D := Bb * D₁)
    (fun ω a => hmul (hbb a) (hv₁b ω a)) hEd
    (G := fun ω σ => β (σ ()) * v₁ ω (σ ()))
    (G' := fun ω σ => β (σ ()) * (b (σ ()) * v₂ ω (σ ())))
    (by fun_prop) (by fun_prop) (C := Bβ * D₁) (C' := Bβ * (Bb * D₂))
    (fun ω σ => hmul (hββ _) (hv₁b _ _)) (fun ω σ => hmul (hββ _) (hmul (hbb _) (hv₂b _ _)))
    (fun ω σ r => ((hv₁d ω (σ ()) r).const_mul (β (σ ()))))
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  have hν (ω : Ω) : IsProbabilityMeasure (μ.tilted (E ω)) := by
    obtain ⟨B, hB⟩ := hEb ω
    exact isProbabilityMeasure_tilted_of_ae_le hE.of_uncurry_left.aemeasurable
      (ae_of_all _ fun a => by simpa only [hupd] using hB (c ω) a) (C := B)
  have e1 (ω : Ω) : ∫ σ : Unit → α, β (σ ()) * v₁ ω (σ ())
      ∂(Measure.pi fun _ : Unit => μ.tilted (E ω)) = ∫ a, β a * v₁ ω a ∂μ.tilted (E ω) :=
    integral_pi_unique _ (fun a => β a * v₁ ω a)
  have e2 (ω : Ω) : ∫ σ : Unit → α, β (σ ()) * (b (σ ()) * v₂ ω (σ ()))
      ∂(Measure.pi fun _ : Unit => μ.tilted (E ω)) =
      ∫ a, β a * (b a * v₂ ω a) ∂μ.tilted (E ω) :=
    integral_pi_unique _ (fun a => β a * (b a * v₂ ω a))
  have e3 (ω : Ω) : ∫ σ : Unit → α, β (σ ()) * v₁ ω (σ ()) * (b (σ default) * v₁ ω (σ default))
      ∂(Measure.pi fun _ : Unit => μ.tilted (E ω)) =
      ∫ a, β a * v₁ ω a * (b a * v₁ ω a) ∂μ.tilted (E ω) :=
    integral_pi_unique _ (fun a => β a * v₁ ω a * (b a * v₁ ω a))
  have e4 (ω : Ω) : ∫ σ : Unit → α, b (σ default) * v₁ ω (σ default)
      ∂(Measure.pi fun _ : Unit => μ.tilted (E ω)) = ∫ a, b a * v₁ ω a ∂μ.tilted (E ω) :=
    integral_pi_unique _ (fun a => b a * v₁ ω a)
  simp only [e1, e2, e3, e4] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have := hν ω
  have i1 : Integrable (fun a => β a * (b a * v₂ ω a)) (μ.tilted (E ω)) :=
    integrable_of_measurable_bound (hβ.mul (hb.mul hv₂.of_uncurry_left))
      (fun a => hmul (hββ a) (hmul (hbb a) (hv₂b ω a)))
  have i2 : Integrable (fun a => β a * v₁ ω a * (b a * v₁ ω a)) (μ.tilted (E ω)) :=
    integrable_of_measurable_bound ((hβ.mul hv₁.of_uncurry_left).mul (hb.mul hv₁.of_uncurry_left))
      (fun a => hmul (hmul (hββ a) (hv₁b ω a)) (hmul (hbb a) (hv₁b ω a)))
  have : ∫ a, β a * b a * (v₂ ω a + v₁ ω a * v₁ ω a) ∂μ.tilted (E ω) =
      (∫ a, β a * (b a * v₂ ω a) ∂μ.tilted (E ω)) +
        ∫ a, β a * v₁ ω a * (b a * v₁ ω a) ∂μ.tilted (E ω) := by
    rw [← integral_add i1 i2]
    exact integral_congr_ae (ae_of_all _ fun a => by ring)
  beta_reduce
  rw [this]
  ring


/-- **Stein in a base coordinate, first moment.** Let `d` be a standard Gaussian coordinate of the
base law `μ`, along whose lines the energy has slope `b v₁` and the speed `v₁` has slope `b v₂`,
and `β` is constant along them. Then `⟨d β v₁⟩ = ⟨β b (v₂ + v₁²)⟩`. -/
theorem IsStdGaussianCoord.integral_tilted_mul_mul {μ : Measure α} [IsFiniteMeasure μ]
    {d : α → ℝ} {upd : α → ℝ → α} (hμ : IsStdGaussianCoord μ d upd) (hd : Integrable d μ)
    (hupd : ∀ a, upd a (d a) = a) {E v₁ v₂ b β : α → ℝ} (hE : Measurable E)
    (hv₁ : Measurable v₁) (hv₂ : Measurable v₂) (hb : Measurable b) (hβ : Measurable β)
    {B D₁ D₂ Bb Bβ : ℝ} (hEb : ∀ a, E a ≤ B) (hv₁b : ∀ a, |v₁ a| ≤ D₁)
    (hv₂b : ∀ a, |v₂ a| ≤ D₂) (hbb : ∀ a, |b a| ≤ Bb) (hββ : ∀ a, |β a| ≤ Bβ)
    (hEd : ∀ a, HasDerivAt (fun τ => E (upd a τ)) (b a * v₁ a) (d a))
    (hv₁d : ∀ a, HasDerivAt (fun τ => v₁ (upd a τ)) (b a * v₂ a) (d a))
    (hβ_upd : ∀ a τ, β (upd a τ) = β a) :
    ∫ a, d a * (β a * v₁ a) ∂μ.tilted E =
      ∫ a, β a * b a * (v₂ a + v₁ a * v₁ a) ∂μ.tilted E := by
  have hmul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have h := hμ.integral_pi_tilted_mul_eq (J := Unit) hd hupd hE (E' := fun a => b a * v₁ a)
    (hb.mul hv₁) hEb (D := Bb * D₁) (fun a => hmul (hbb a) (hv₁b a)) hEd ()
    (Φ := fun σ => β (σ ()) * v₁ (σ ())) (Φ' := fun σ => β (σ ()) * (b (σ ()) * v₂ (σ ())))
    (by fun_prop) (by fun_prop) (C := Bβ * D₁) (C' := Bβ * (Bb * D₂))
    (fun σ => hmul (hββ _) (hv₁b _)) (fun σ => hmul (hββ _) (hmul (hbb _) (hv₂b _)))
    (fun σ => by
      simp only [update_self, hβ_upd]
      exact (hv₁d (σ ())).const_mul (β (σ ())))
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  have hν : IsProbabilityMeasure (μ.tilted E) :=
    isProbabilityMeasure_tilted_of_ae_le hE.aemeasurable (ae_of_all _ hEb) (C := B)
  have hL := integral_pi_unique (ι := Unit) (μ.tilted E) (fun a => d a * (β a * v₁ a))
  have hR := integral_pi_unique (ι := Unit) (μ.tilted E)
    (fun a => β a * (b a * v₂ a) + β a * v₁ a * (b a * v₁ a))
  refine (hL.symm.trans h).trans (hR.trans (integral_congr_ae (ae_of_all _ fun a => ?_)))
  ring

/-- **First moment of a Gibbs average whose speed is moved by Gaussian coordinates.** The speed
is `h(ω, a) = ∑_j β_j(a) c_j(ω) + β_d(a) d(a)`, a combination of standard Gaussian coordinates `c_j`
of the disorder (along which the energy has slope `b_j v₁`) and one standard Gaussian coordinate
`d` of the base law (slope `b_d v₁`). If the field and its speed are uncorrelated,
`∑_j b_j β_j + b_d β_d = 0`, then `ω ↦ ⟨h v₁⟩_ω` is integrable and
`𝔼 ⟨h v₁⟩ = - 𝔼 ⟨(∑_j β_j(τ¹) b_j(τ²)) v₁(τ¹) v₁(τ²)⟩`, the average of independent replicas
`τ¹, τ²` of `μ.tilted (E ω)`. -/
theorem integral_integral_coord_sum_tilted_eq {ι : Type*} [Fintype ι] {μ : Measure α}
    [IsFiniteMeasure μ] [NeZero μ] {P : Measure Ω} [IsFiniteMeasure P] {c : ι → Ω → ℝ}
    {upd : ι → Ω → ℝ → Ω} (hP : ∀ j, IsStdGaussianCoord P (c j) (upd j))
    (hc : ∀ j, Integrable (c j) P) (hupd : ∀ j ω, upd j ω (c j ω) = ω) {d : α → ℝ}
    {updb : α → ℝ → α} (hμ : IsStdGaussianCoord μ d updb) (hd : Integrable d μ)
    (hupdb : ∀ a, updb a (d a) = a) {E v₁ v₂ : Ω → α → ℝ} {b β : ι → α → ℝ} {bd βd : α → ℝ}
    (hE : Measurable (uncurry E)) (hv₁ : Measurable (uncurry v₁))
    (hv₂ : Measurable (uncurry v₂)) (hb : ∀ j, Measurable (b j)) (hβ : ∀ j, Measurable (β j))
    (hbd : Measurable bd) (hβd : Measurable βd)
    (hEb : ∀ j ω, ∃ B, ∀ r a, E (upd j ω r) a ≤ B) (hEb₀ : ∀ ω, ∃ B, ∀ a, E ω a ≤ B)
    {D₁ D₂ Bb Bβ : ℝ} (hv₁b : ∀ ω a, |v₁ ω a| ≤ D₁) (hv₂b : ∀ ω a, |v₂ ω a| ≤ D₂)
    (hbb : ∀ j a, |b j a| ≤ Bb) (hββ : ∀ j a, |β j a| ≤ Bβ) (hbdb : ∀ a, |bd a| ≤ Bb)
    (hβdb : ∀ a, |βd a| ≤ Bβ)
    (hEd : ∀ j ω a r, HasDerivAt (fun q => E (upd j ω q) a) (b j a * v₁ (upd j ω r) a) r)
    (hv₁d : ∀ j ω a r, HasDerivAt (fun q => v₁ (upd j ω q) a) (b j a * v₂ (upd j ω r) a) r)
    (hEd' : ∀ ω a, HasDerivAt (fun τ => E ω (updb a τ)) (bd a * v₁ ω a) (d a))
    (hv₁d' : ∀ ω a, HasDerivAt (fun τ => v₁ ω (updb a τ)) (bd a * v₂ ω a) (d a))
    (hβd_upd : ∀ a τ, βd (updb a τ) = βd a)
    (hcancel : ∀ a, ∑ j, b j a * β j a + bd a * βd a = 0) :
    Integrable (fun ω => ∫ a, (∑ j, β j a * c j ω + βd a * d a) * v₁ ω a ∂μ.tilted (E ω)) P ∧
    ∫ ω, ∫ a, (∑ j, β j a * c j ω + βd a * d a) * v₁ ω a ∂μ.tilted (E ω) ∂P =
      -∫ ω, ∫ τ : Fin 2 → α, (∑ j, β j (τ 0) * b j (τ 1)) * (v₁ ω (τ 0) * v₁ ω (τ 1))
        ∂(Measure.pi fun _ : Fin 2 => μ.tilted (E ω)) ∂P := by
  have hmul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hν (ω : Ω) : IsProbabilityMeasure (μ.tilted (E ω)) := by
    obtain ⟨B, hB⟩ := hEb₀ ω
    exact isProbabilityMeasure_tilted_of_ae_le hE.of_uncurry_left.aemeasurable
      (ae_of_all _ hB) (C := B)
  have hv₁m (ω : Ω) : Measurable (v₁ ω) := hv₁.of_uncurry_left
  have hv₂m (ω : Ω) : Measurable (v₂ ω) := hv₂.of_uncurry_left
  have hβv (j : ι) : Measurable fun p : Ω × α => β j p.2 * v₁ p.1 p.2 :=
    ((hβ j).comp measurable_snd).mul hv₁
  have hbv (j : ι) : Measurable fun p : Ω × α => b j p.2 * v₁ p.1 p.2 :=
    ((hb j).comp measurable_snd).mul hv₁
  have hA (j : ι) : Measurable fun p : Ω × α =>
      β j p.2 * b j p.2 * (v₂ p.1 p.2 + v₁ p.1 p.2 * v₁ p.1 p.2) :=
    (((hβ j).comp measurable_snd).mul ((hb j).comp measurable_snd)).mul (hv₂.add (hv₁.mul hv₁))
  have hAd : Measurable fun p : Ω × α =>
      βd p.2 * bd p.2 * (v₂ p.1 p.2 + v₁ p.1 p.2 * v₁ p.1 p.2) :=
    ((hβd.comp measurable_snd).mul (hbd.comp measurable_snd)).mul (hv₂.add (hv₁.mul hv₁))
  have hAb (j : ι) (ω : Ω) (a : α) : |β j a * b j a * (v₂ ω a + v₁ ω a * v₁ ω a)| ≤
      Bβ * Bb * (D₂ + D₁ * D₁) :=
    hmul (hmul (hββ j a) (hbb j a)) ((abs_add_le _ _).trans (add_le_add (hv₂b ω a)
      (hmul (hv₁b ω a) (hv₁b ω a))))
  have hAdb (ω : Ω) (a : α) : |βd a * bd a * (v₂ ω a + v₁ ω a * v₁ ω a)| ≤
      Bβ * Bb * (D₂ + D₁ * D₁) :=
    hmul (hmul (hβdb a) (hbdb a)) ((abs_add_le _ _).trans (add_le_add (hv₂b ω a)
      (hmul (hv₁b ω a) (hv₁b ω a))))
  -- the averages
  have hTm (j : ι) : Measurable fun ω => ∫ a, β j a * v₁ ω a ∂μ.tilted (E ω) :=
    measurable_integral_tilted_dep (e := E) (Y := fun ω a => β j a * v₁ ω a) hE (hβv j)
  have hUm (j : ι) : Measurable fun ω => ∫ a, b j a * v₁ ω a ∂μ.tilted (E ω) :=
    measurable_integral_tilted_dep (e := E) (Y := fun ω a => b j a * v₁ ω a) hE (hbv j)
  have hAm (j : ι) : Measurable fun ω =>
      ∫ a, β j a * b j a * (v₂ ω a + v₁ ω a * v₁ ω a) ∂μ.tilted (E ω) :=
    measurable_integral_tilted_dep (e := E) (Y := fun ω a =>
      β j a * b j a * (v₂ ω a + v₁ ω a * v₁ ω a)) hE (hA j)
  have hAdm : Measurable fun ω =>
      ∫ a, βd a * bd a * (v₂ ω a + v₁ ω a * v₁ ω a) ∂μ.tilted (E ω) :=
    measurable_integral_tilted_dep (e := E) (Y := fun ω a =>
      βd a * bd a * (v₂ ω a + v₁ ω a * v₁ ω a)) hE hAd
  have hTb (j : ι) (ω : Ω) : |∫ a, β j a * v₁ ω a ∂μ.tilted (E ω)| ≤ Bβ * D₁ := by
    have := hν ω
    exact abs_integral_le_of_forall_abs_le _ fun a => hmul (hββ j a) (hv₁b ω a)
  have hUb (j : ι) (ω : Ω) : |∫ a, b j a * v₁ ω a ∂μ.tilted (E ω)| ≤ Bb * D₁ := by
    have := hν ω
    exact abs_integral_le_of_forall_abs_le _ fun a => hmul (hbb j a) (hv₁b ω a)
  have hAbb (j : ι) (ω : Ω) : |∫ a, β j a * b j a * (v₂ ω a + v₁ ω a * v₁ ω a)
      ∂μ.tilted (E ω)| ≤ Bβ * Bb * (D₂ + D₁ * D₁) := by
    have := hν ω
    exact abs_integral_le_of_forall_abs_le _ fun a => hAb j ω a
  have hAdbb (ω : Ω) : |∫ a, βd a * bd a * (v₂ ω a + v₁ ω a * v₁ ω a)
      ∂μ.tilted (E ω)| ≤ Bβ * Bb * (D₂ + D₁ * D₁) := by
    have := hν ω
    exact abs_integral_le_of_forall_abs_le _ fun a => hAdb ω a
  -- base coordinate, pointwise in the disorder
  have hbase (ω : Ω) : ∫ a, d a * (βd a * v₁ ω a) ∂μ.tilted (E ω) =
      ∫ a, βd a * bd a * (v₂ ω a + v₁ ω a * v₁ ω a) ∂μ.tilted (E ω) := by
    obtain ⟨B, hB⟩ := hEb₀ ω
    exact hμ.integral_tilted_mul_mul hd hupdb (hE.of_uncurry_left) (hv₁m ω) (hv₂m ω) hbd hβd hB
      (hv₁b ω) (hv₂b ω) hbdb hβdb (hEd' ω) (hv₁d' ω) hβd_upd
  -- quenched coordinates
  have hquen (j : ι) : ∫ ω, c j ω * ∫ a, β j a * v₁ ω a ∂μ.tilted (E ω) ∂P =
      ∫ ω, ((∫ a, β j a * b j a * (v₂ ω a + v₁ ω a * v₁ ω a) ∂μ.tilted (E ω)) -
        (∫ a, β j a * v₁ ω a ∂μ.tilted (E ω)) * ∫ a, b j a * v₁ ω a ∂μ.tilted (E ω)) ∂P :=
    (hP j).integral_mul_integral_tilted_mul (hc j) (hupd j) hE hv₁ hv₂ (hb j) (hβ j) (hEb j)
      hv₁b hv₂b (hbb j) (hββ j) (hEd j) (hv₁d j)
  -- integrability facts
  have hIj (j : ι) (ω : Ω) : Integrable (fun a => β j a * v₁ ω a) (μ.tilted (E ω)) := by
    have := hν ω
    exact integrable_of_measurable_bound ((hβ j).mul (hv₁m ω))
      (fun a => hmul (hββ j a) (hv₁b ω a))
  have hId (ω : Ω) : Integrable (fun a => d a * (βd a * v₁ ω a)) (μ.tilted (E ω)) := by
    obtain ⟨B, hB⟩ := hEb₀ ω
    refine integrable_tilted_of_ae_le hE.of_uncurry_left.aemeasurable (ae_of_all _ hB)
      (hd.mul_bdd (hβd.mul (hv₁m ω)).aestronglyMeasurable (c := Bβ * D₁)
        (ae_of_all _ fun a => ?_))
    rw [Real.norm_eq_abs]
    exact hmul (hβdb a) (hv₁b ω a)
  have hpt (ω : Ω) : ∫ a, (∑ j, β j a * c j ω + βd a * d a) * v₁ ω a ∂μ.tilted (E ω) =
      (∑ j, c j ω * ∫ a, β j a * v₁ ω a ∂μ.tilted (E ω)) +
        ∫ a, βd a * bd a * (v₂ ω a + v₁ ω a * v₁ ω a) ∂μ.tilted (E ω) := by
    rw [← hbase ω]
    have e : (fun a => (∑ j, β j a * c j ω + βd a * d a) * v₁ ω a) = fun a =>
        (∑ j, c j ω * (β j a * v₁ ω a)) + d a * (βd a * v₁ ω a) := by
      funext a
      rw [add_mul, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · ring
    rw [e, integral_add (integrable_finsetSum _ fun j _ => (hIj j ω).const_mul _) (hId ω),
      integral_finsetSum _ fun j _ => (hIj j ω).const_mul _]
    simp only [integral_const_mul]
  have hcancel_int (ω : Ω) : (∑ j, ∫ a, β j a * b j a * (v₂ ω a + v₁ ω a * v₁ ω a)
      ∂μ.tilted (E ω)) + ∫ a, βd a * bd a * (v₂ ω a + v₁ ω a * v₁ ω a) ∂μ.tilted (E ω) = 0 := by
    have := hν ω
    have hi (j : ι) : Integrable (fun a => β j a * b j a * (v₂ ω a + v₁ ω a * v₁ ω a))
        (μ.tilted (E ω)) :=
      integrable_of_measurable_bound
        (((hβ j).mul (hb j)).mul (hv₂m ω |>.add ((hv₁m ω).mul (hv₁m ω))))
        (fun a => hAb j ω a)
    have hid : Integrable (fun a => βd a * bd a * (v₂ ω a + v₁ ω a * v₁ ω a))
        (μ.tilted (E ω)) :=
      integrable_of_measurable_bound
        ((hβd.mul hbd).mul (hv₂m ω |>.add ((hv₁m ω).mul (hv₁m ω))))
        (fun a => hAdb ω a)
    rw [← integral_finsetSum _ fun j _ => hi j,
      ← integral_add (integrable_finsetSum _ fun j _ => hi j) hid]
    refine (integral_congr_ae (ae_of_all _ fun a => ?_)).trans (integral_zero _ _)
    rw [← Finset.sum_mul, ← add_mul]
    have := hcancel a
    rw [show (∑ j, β j a * b j a) + βd a * bd a = (∑ j, b j a * β j a) + bd a * βd a by
      simp only [mul_comm]] 
    simp [this]
  -- two-replica form
  have hpair (ω : Ω) : ∫ τ : Fin 2 → α, (∑ j, β j (τ 0) * b j (τ 1)) * (v₁ ω (τ 0) * v₁ ω (τ 1))
      ∂(Measure.pi fun _ : Fin 2 => μ.tilted (E ω)) =
      ∑ j, (∫ a, β j a * v₁ ω a ∂μ.tilted (E ω)) * ∫ a, b j a * v₁ ω a ∂μ.tilted (E ω) := by
    have := hν ω
    have e : (fun τ : Fin 2 → α => (∑ j, β j (τ 0) * b j (τ 1)) * (v₁ ω (τ 0) * v₁ ω (τ 1))) =
        fun τ => ∑ j, (β j (τ 0) * v₁ ω (τ 0)) * (b j (τ 1) * v₁ ω (τ 1)) := by
      funext τ
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => integral_pi_fin_two_mul_fun (μ.tilted (E ω))
        (fun a => β j a * v₁ ω a) (fun a => b j a * v₁ ω a)
    · intro j _
      refine integrable_of_measurable_bound (M := Bβ * D₁ * (Bb * D₁)) (by fun_prop) fun τ => ?_
      exact hmul (hmul (hββ j _) (hv₁b ω _)) (hmul (hbb j _) (hv₁b ω _))
  -- assemble
  have hint1 (j : ι) : Integrable (fun ω => c j ω * ∫ a, β j a * v₁ ω a ∂μ.tilted (E ω)) P :=
    (hc j).bdd_mul_of_abs_le (hTm j).aestronglyMeasurable (ae_of_all _ (hTb j)) |>.congr
      (ae_of_all _ fun ω => mul_comm _ _)
  have hint2 : Integrable (fun ω =>
      ∫ a, βd a * bd a * (v₂ ω a + v₁ ω a * v₁ ω a) ∂μ.tilted (E ω)) P :=
    integrable_of_measurable_bound hAdm hAdbb
  have hint3 (j : ι) : Integrable (fun ω =>
      (∫ a, β j a * b j a * (v₂ ω a + v₁ ω a * v₁ ω a) ∂μ.tilted (E ω)) -
        (∫ a, β j a * v₁ ω a ∂μ.tilted (E ω)) * ∫ a, b j a * v₁ ω a ∂μ.tilted (E ω)) P :=
    integrable_of_measurable_bound (M := Bβ * Bb * (D₂ + D₁ * D₁) + Bβ * D₁ * (Bb * D₁))
      ((hAm j).sub ((hTm j).mul (hUm j))) fun ω =>
      (abs_sub _ _).trans (add_le_add (hAbb j ω) (hmul (hTb j ω) (hUb j ω)))
  simp only [hpt, hpair]
  refine ⟨(integrable_finsetSum _ fun j _ => hint1 j).add hint2, ?_⟩
  rw [integral_add (integrable_finsetSum _ fun j _ => hint1 j) hint2,
    integral_finsetSum _ fun j _ => hint1 j]
  simp only [hquen]
  rw [← integral_finsetSum _ fun j _ => hint3 j,
    ← integral_add (integrable_finsetSum _ fun j _ => hint3 j) hint2, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Finset.sum_sub_distrib]
  have := hcancel_int ω
  linarith

end ProbabilityTheory
