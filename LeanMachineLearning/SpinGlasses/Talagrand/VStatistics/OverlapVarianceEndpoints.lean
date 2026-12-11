/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtAddSq
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceBase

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

/-- Each tilted replica integral of a spin observable is a bounded measurable integrand. -/
theorem integrable_spin_pi_smartPathFieldEnergy {N M : ℕ} {R : Type*} [Fintype R]
    (E : SmartPathState N M → ℝ) (μ : Measure (SmartPathState N M))
    (G : (R → PerceptronSpin N) → ℝ) :
    Integrable (fun σ : R → SmartPathState N M => G (fun r => (σ r).1))
      (Measure.pi fun _ : R => μ.tilted E) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite G
  exact Integrable.of_bound (measurable_spin_only G).aestronglyMeasurable |C|
    (ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact (hC _).trans (le_abs_self _))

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
  have h := abs_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo (C := C) hcont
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
  obtain ⟨E, hE⟩ : ∃ E : (Fin M → Fin (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ,
      E = fun g τ => 1 / ((N : ℝ) + 1) * ∑ p : Fin M × Fin M with (Prod.fst p) < (Prod.snd p),
        u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g (Prod.fst p) i * ((τ i : ℤ) : ℝ))
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g (Prod.snd p) i * ((τ i : ℤ) : ℝ)) := ⟨_, rfl⟩
  obtain ⟨ov, hov⟩ : ∃ ov : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ,
      ov = fun σ => (∑ i, (((σ 0 i : ℤˣ) : ℤ) : ℝ) * (((σ 1 i : ℤˣ) : ℤ) : ℝ)) /
        ((N : ℝ) + 1) := ⟨_, rfl⟩
  have key : ∀ r : ℝ, GibbsOverlapVar[N, M, u, r] =
      ∫ g : Fin M → Fin (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, (ov σ - r) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E g))
        ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) := by
    intro r
    subst hE hov
    rfl
  have hEm : ∀ a, Measurable fun g => E g a := by
    intro a
    subst hE
    refine Measurable.const_mul (Finset.measurable_sum _ fun p _ => ?_) _
    refine hu.comp (Measurable.prodMk ?_ ?_) <;>
      refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _ <;> fun_prop
  have hov1 : ∀ σ, |ov σ| ≤ 1 := by
    intro σ
    subst hov
    have := abs_inv_mul_dotProduct_le_one (c := (N : ℝ) + 1) (ι := Fin (N + 1)) (by simp)
      (fun i => (((σ 0 i : ℤˣ) : ℤ) : ℝ)) (fun i => (((σ 1 i : ℤˣ) : ℤ) : ℝ))
      (fun i => abs_units_cast_le_one _) (fun i => abs_units_cast_le_one _)
    simpa [dotProduct, div_eq_inv_mul] using this
  have hbound : ∀ r : ℝ, ∀ σ, (ov σ - r) ^ 2 ≤ (1 + |r|) ^ 2 := by
    intro r σ
    have h1 : |ov σ - r| ≤ 1 + |r| := (abs_sub _ _).trans (add_le_add (hov1 σ) le_rfl)
    calc (ov σ - r) ^ 2 = |ov σ - r| ^ 2 := (sq_abs _).symm
      _ ≤ _ := by gcongr
  have hm : ∀ r : ℝ, Measurable fun g => ∫ σ, (ov σ - r) ^ 2
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E g)) := fun r =>
    measurable_integral_pi_count_tilted (g := E) hEm (Θ := fun _ σ => (ov σ - r) ^ 2)
      fun σ => measurable_const
  have hi : ∀ r : ℝ, Integrable (fun g => ∫ σ, (ov σ - r) ^ 2
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E g)))
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) := by
    intro r
    refine Integrable.of_bound (hm r).aestronglyMeasurable ((1 + |r|) ^ 2) (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs]
    exact abs_integral_le_of_forall_abs_le _ fun σ => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hbound r σ
  have hpt : ∀ g, (q - q') ^ 2 ≤ 2 * ∫ σ, (ov σ - q) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E g)) +
      2 * ∫ σ, (ov σ - q') ^ 2 ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E g)) := by
    intro g
    have h1 : ∫ _σ : Fin 2 → Fin (N + 1) → ℤˣ, (q - q') ^ 2
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E g)) = (q - q') ^ 2 := by simp
    have h2 := integral_mono (μ := Measure.pi fun _ : Fin 2 => Measure.count.tilted (E g))
      (integrable_const ((q - q') ^ 2))
      ((Integrable.of_finite (f := fun σ => 2 * (ov σ - q) ^ 2 + 2 * (ov σ - q') ^ 2)))
      (fun σ => by
        have : q - q' = (ov σ - q') - (ov σ - q) := by ring
        rw [this]
        nlinarith [sq_nonneg ((ov σ - q') + (ov σ - q))])
    rw [h1, integral_add (Integrable.of_finite) (Integrable.of_finite), integral_const_mul,
      integral_const_mul] at h2
    exact h2
  rw [key q, key q']
  have h3 := integral_mono (μ := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) =>
      gaussianReal 0 1) (integrable_const ((q - q') ^ 2))
    (g := fun g => 2 * ∫ σ, (ov σ - q) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E g)) +
      2 * ∫ σ, (ov σ - q') ^ 2 ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E g)))
    (((hi q).const_mul 2).add ((hi q').const_mul 2)) hpt
  rw [integral_add ((hi q).const_mul 2) ((hi q').const_mul 2), integral_const_mul,
    integral_const_mul] at h3
  simpa using h3

/-- **Lemma 5.2.1 at `t = 0`, applied to (5.84).**  If `q = E tanh²(z √v)` then
`ν₀((ε₁ε₂ - q)(R⁻₁₂ - q)) = (E tanh² Y - q) ν₀(R⁻₁₂ - q) = 0`, `Y ∼ 𝒩(0, v)`. -/
theorem integral_gObs_zero_eq_zero {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D)
    (N M : ℕ) (v : ℝ≥0) (q : ℝ) (hq : q = ∫ z, Real.tanh (z * √(v : ℝ)) ^ 2 ∂gaussianReal 0 1) :
    𝔼ᴿ⟨gObs[N, (fun r => (σ r).1), q]⟩[ω, σ; Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 0,
      smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
        gaussianReal 0 1) v] = 0 := by
  have hfield := hu.toField (M := M) (1 / ((N : ℝ) + 1))
  have hVm := hfield.measurable
  have hVle := hfield.le
  have hPold : IsProbabilityMeasure (smartPathDisorder (Measure.pi fun _ : Fin M =>
      Measure.pi fun _ : Fin N => gaussianReal 0 1) v) := by
    rw [smartPathDisorder_eq]; infer_instance
  obtain ⟨F, hF⟩ : ∃ F : (Fin 2 → Fin N → ℤˣ) → ℝ, F = fun s =>
      (∑ i : Fin N, (((s 0 i : ℤˣ) : ℤ) : ℝ) * (((s 1 i : ℤˣ) : ℤ) : ℝ)) / ((N : ℝ) + 1) - q :=
    ⟨_, rfl⟩
  -- Fubini: the quenched average is the iterated integral of the decoupling statement
  have hfub : ∀ G : (Fin 2 → PerceptronSpin N) → ℝ,
      𝔼ᴿ⟨G (fun r => (σ r).1)⟩[ω, σ; Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 0,
        smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v] =
      ∫ ω : (Fin M → Fin N → ℝ) × (Fin M → ℝ), ∫ y, ∫ x : Fin 2 → SmartPathState N M,
        G (fun l => (x l).1) ∂(Measure.pi fun _ : Fin 2 => (smartPathBase N M).tilted
          (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) 0 (ω, y)))
        ∂(gaussianReal 0 v)
        ∂((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
    intro G
    rw [smartPathDisorder_eq]
    exact integral_prod _ (by
      have := integrable_integral_pi_smartPathFieldEnergy (R := Fin 2) (N := N) (M := M) hVm hVle 0
        (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v) G
      rwa [smartPathDisorder_eq] at this)
  have hdec := integral_smartPathFieldEnergy_decoupled_endpoint (N := N) (M := M) (n := 2) hVm
    hVle v (Finset.univ : Finset (Fin 2)) F
  dsimp only at hdec
  obtain ⟨h1, -⟩ := hdec
  have htanh : ∫ y, Real.tanh y ^ (Finset.univ : Finset (Fin 2)).card ∂gaussianReal 0 v = q := by
    rw [hq, gaussianReal_zero_eq_map_sqrt_mul, integral_map (by fun_prop)
      (by fun_prop : AEStronglyMeasurable (fun y : ℝ => Real.tanh y ^
        (Finset.univ : Finset (Fin 2)).card) _)]
    simp only [Finset.card_univ, Fintype.card_fin, mul_comm]
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : (Fin 2 → PerceptronSpin N) → ℝ, G₁ = fun s =>
      F (fun l => (s l).1) * ∏ l ∈ (Finset.univ : Finset (Fin 2)), (((s l).2 : ℤˣ) : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨G₂, hG₂⟩ : ∃ G₂ : (Fin 2 → PerceptronSpin N) → ℝ, G₂ = fun s => F (fun l => (s l).1) :=
    ⟨_, rfl⟩
  have e1 := hfub G₁
  have e2 := hfub G₂
  subst hG₁ hG₂
  rw [htanh] at h1
  have hlin : 𝔼ᴿ⟨gObs[N, (fun r => (σ r).1), q]⟩[ω, σ; Fin 2,
      pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 0,
      smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
        gaussianReal 0 1) v] =
      (𝔼ᴿ⟨(fun s => F (fun l => (s l).1) * ∏ l ∈ (Finset.univ : Finset (Fin 2)),
          (((s l).2 : ℤˣ) : ℝ)) (fun r => (σ r).1)⟩[ω, σ; Fin 2,
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 0,
        smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v]) -
      q * 𝔼ᴿ⟨(fun s => F (fun l => (s l).1)) (fun r => (σ r).1)⟩[ω, σ; Fin 2,
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 0,
        smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v] := by
    have hi1 := integrable_integral_pi_smartPathFieldEnergy (R := Fin 2) (N := N) (M := M) hVm hVle
      0 (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
        gaussianReal 0 1) v) (fun s => F (fun l => (s l).1) * ∏ l ∈ (Finset.univ : Finset (Fin 2)),
          (((s l).2 : ℤˣ) : ℝ))
    have hi2 := integrable_integral_pi_smartPathFieldEnergy (R := Fin 2) (N := N) (M := M) hVm hVle
      0 (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
        gaussianReal 0 1) v) (fun s => F (fun l => (s l).1))
    rw [← integral_const_mul, ← integral_sub hi1 (hi2.const_mul q)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    beta_reduce
    have := isProbabilityMeasure_tilted_smartPathFieldEnergy (μ := smartPathBase N M) hVm hVle ω 0
    rw [← integral_const_mul, ← integral_sub
      (integrable_spin_pi_smartPathFieldEnergy _ _ (fun s : Fin 2 → PerceptronSpin N =>
        F (fun l => (s l).1) * ∏ l ∈ (Finset.univ : Finset (Fin 2)), (((s l).2 : ℤˣ) : ℝ)))
      ((integrable_spin_pi_smartPathFieldEnergy _ _ (fun s : Fin 2 → PerceptronSpin N =>
        F (fun l => (s l).1))).const_mul q)]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [hF, Fin.prod_univ_two]
    ring
  rw [hlin, e1, e2, h1]
  ring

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
    rw [he, abs_mul, abs_units_cast_eq_one, abs_units_cast_eq_one, one_mul]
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

/-- **`ν(g²)^{1/2} ≤ 2 (ν((R₁₂ - q)²)^{1/2} + 1/(N+1))`** for `g = (ε₁ε₂ - q)(R⁻₁₂ - q)`:
`|ε₁ε₂ - q| ≤ 2` and `R⁻₁₂ - q = (R₁₂ - q) - ε₁ε₂/(N+1)` (Minkowski in `L²`). -/
theorem sqrt_integral_gObs_sq_le {u : ℝ → ℝ → ℝ} (hu : Measurable (uncurry u)) {D : ℝ}
    (hD : ∀ x y, u x y ≤ D) (N M : ℕ) (v : ℝ≥0) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    √(𝔼ᴿ⟨gObs[N, (fun r => (σ r).1), q] ^ 2⟩[ω, σ; Fin 2,
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, s,
        smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v]) ≤
      2 * (√(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, s,
          smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v]) + 1 / ((N : ℝ) + 1)) := by
  have hc0 : 0 < 1 / ((N : ℝ) + 1) := by positivity
  have hVm : Measurable (pairFieldEnergy (M := M) (1 / ((N : ℝ) + 1)) u) := by
    rw [show pairFieldEnergy (M := M) (1 / ((N : ℝ) + 1)) u = fun S : Fin M → ℝ =>
      1 / ((N : ℝ) + 1) / 2 * ∑ k₁, ∑ k₂ ∈ Finset.univ.erase k₁, u (S k₁) (S k₂) from
      funext fun S => pairFieldEnergy_def _ _ S]
    refine Measurable.const_mul (Finset.measurable_sum _ fun k₁ _ =>
      Finset.measurable_sum _ fun k₂ _ => ?_) _
    exact hu.comp (f := fun S : Fin M → ℝ => (S k₁, S k₂))
      ((measurable_pi_apply k₁).prodMk (measurable_pi_apply k₂))
  have hVle : ∀ S : Fin M → ℝ, pairFieldEnergy (1 / ((N : ℝ) + 1)) u S ≤
      1 / ((N : ℝ) + 1) / 2 * ∑ k₁ : Fin M, ∑ k₂ ∈ Finset.univ.erase k₁, D := fun S => by
    rw [pairFieldEnergy_def]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ =>
      hD _ _) (by positivity)
  have hPold : IsProbabilityMeasure (smartPathDisorder (Measure.pi fun _ : Fin M =>
      Measure.pi fun _ : Fin N => gaussianReal 0 1) v) := by
    rw [smartPathDisorder_eq]; infer_instance
  obtain ⟨Gx, hGx⟩ : ∃ Gx : (Fin 2 → PerceptronSpin N) → ℝ, Gx = fun t =>
      (((∑ i, (((t 0).1 i : ℤˣ) : ℤ) * (((t 1).1 i : ℤˣ) : ℤ) : ℝ) +
        (((t 0).2 : ℤ) : ℝ) * (((t 1).2 : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Gg, hGg⟩ : ∃ Gg : (Fin 2 → PerceptronSpin N) → ℝ, Gg = fun t => gObs[N, t, q] ^ 2 :=
    ⟨_, rfl⟩
  -- the pointwise bound, for every spin configuration
  have hpt : ∀ θ : ℝ, 0 < θ → ∀ t : Fin 2 → PerceptronSpin N,
      Gg t ≤ (1 + θ) * (4 * Gx t) + (1 + θ⁻¹) * (4 * (1 / ((N : ℝ) + 1)) ^ 2) := by
    intro θ hθ t
    subst hGx hGg
    exact gObs_sq_le (by rw [abs_of_nonneg hq.1]; exact hq.2) hθ t
  have hGgn : ∀ t, 0 ≤ Gg t := by intro t; subst hGg; exact sq_nonneg _
  have hGxn : ∀ t, 0 ≤ Gx t := by intro t; subst hGx; exact sq_nonneg _
  have hEG : 𝔼ᴿ⟨gObs[N, (fun r => (σ r).1), q] ^ 2⟩[ω, σ; Fin 2,
      pairFieldEnergy (1 / ((N : ℝ) + 1)) u, s,
      smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
        gaussianReal 0 1) v] = ∫ ω, ∫ σ : Fin 2 → SmartPathState N M, Gg (fun r => (σ r).1)
        ∂(Measure.pi fun _ : Fin 2 => (smartPathBase N M).tilted
          (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) s ω))
        ∂(smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v) := by
    subst hGg; rfl
  have hEX : 𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, s,
      smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
        gaussianReal 0 1) v] = ∫ ω, ∫ σ : Fin 2 → SmartPathState N M, Gx (fun r => (σ r).1)
        ∂(Measure.pi fun _ : Fin 2 => (smartPathBase N M).tilted
          (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) s ω))
        ∂(smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v) := by
    subst hGx; rfl
  rw [hEG, hEX]
  generalize smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
    gaussianReal 0 1) v = P at hPold ⊢
  generalize pairFieldEnergy (M := M) (1 / ((N : ℝ) + 1)) u = V at hVm hVle ⊢
  have hint : ∀ G : (Fin 2 → PerceptronSpin N) → ℝ, Integrable (fun ω => ∫ σ : Fin 2 →
      SmartPathState N M, G (fun r => (σ r).1)
      ∂(Measure.pi fun _ : Fin 2 => (smartPathBase N M).tilted (smartPathFieldEnergy V s ω))) P :=
    fun G => integrable_integral_pi_smartPathFieldEnergy hVm hVle s P G
  have hinner : ∀ θ : ℝ, 0 < θ → ∀ ω : SmartPathDisorder N M,
      ∫ σ : Fin 2 → SmartPathState N M, Gg (fun r => (σ r).1)
        ∂(Measure.pi fun _ : Fin 2 => (smartPathBase N M).tilted (smartPathFieldEnergy V s ω)) ≤
      (1 + θ) * (4 * ∫ σ : Fin 2 → SmartPathState N M, Gx (fun r => (σ r).1)
        ∂(Measure.pi fun _ : Fin 2 => (smartPathBase N M).tilted (smartPathFieldEnergy V s ω))) +
        (1 + θ⁻¹) * (4 * (1 / ((N : ℝ) + 1)) ^ 2) := by
    intro θ hθ ω
    have := isProbabilityMeasure_tilted_smartPathFieldEnergy (μ := smartPathBase N M) hVm hVle ω s
    have hGxi := integrable_spin_pi_smartPathFieldEnergy
      (smartPathFieldEnergy V s ω) (smartPathBase N M) Gx (R := Fin 2)
    have h := integral_mono (integrable_spin_pi_smartPathFieldEnergy
      (smartPathFieldEnergy V s ω) (smartPathBase N M) Gg (R := Fin 2))
      (g := fun σ : Fin 2 → SmartPathState N M => (1 + θ) * (4 * Gx (fun r => (σ r).1)) +
        (1 + θ⁻¹) * (4 * (1 / ((N : ℝ) + 1)) ^ 2))
      ((hGxi.const_mul 4).const_mul (1 + θ) |>.add (integrable_const
        ((1 + θ⁻¹) * (4 * (1 / ((N : ℝ) + 1)) ^ 2))))
      (fun σ => hpt θ hθ _)
    rw [integral_add ((hGxi.const_mul 4).const_mul (1 + θ)) (integrable_const _),
      integral_const_mul, integral_const_mul] at h
    simpa using h
  have key : ∀ θ : ℝ, 0 < θ → ∫ ω, ∫ σ : Fin 2 → SmartPathState N M, Gg (fun r => (σ r).1)
        ∂(Measure.pi fun _ : Fin 2 => (smartPathBase N M).tilted (smartPathFieldEnergy V s ω))
        ∂P ≤
      (1 + θ) * (4 * ∫ ω, ∫ σ : Fin 2 → SmartPathState N M, Gx (fun r => (σ r).1)
        ∂(Measure.pi fun _ : Fin 2 => (smartPathBase N M).tilted (smartPathFieldEnergy V s ω))
        ∂P) + (1 + θ⁻¹) * (4 * (1 / ((N : ℝ) + 1)) ^ 2) := by
    intro θ hθ
    have h := integral_mono_of_nonneg (μ := P) (ae_of_all _ fun ω => integral_nonneg fun σ =>
      hGgn _) (g := fun ω => (1 + θ) * (4 * ∫ σ : Fin 2 → SmartPathState N M,
        Gx (fun r => (σ r).1)
        ∂(Measure.pi fun _ : Fin 2 => (smartPathBase N M).tilted (smartPathFieldEnergy V s ω))) +
        (1 + θ⁻¹) * (4 * (1 / ((N : ℝ) + 1)) ^ 2)) 
      ((((hint Gx).const_mul 4).const_mul (1 + θ)).add (integrable_const
        ((1 + θ⁻¹) * (4 * (1 / ((N : ℝ) + 1)) ^ 2)))) (ae_of_all _ (hinner θ hθ))
    rw [integral_add (((hint Gx).const_mul 4).const_mul (1 + θ)) (integrable_const _),
      integral_const_mul, integral_const_mul] at h
    simpa using h
  have hA : 0 ≤ 4 * ∫ ω, ∫ σ : Fin 2 → SmartPathState N M, Gx (fun r => (σ r).1)
        ∂(Measure.pi fun _ : Fin 2 => (smartPathBase N M).tilted (smartPathFieldEnergy V s ω))
        ∂P := by
    refine mul_nonneg (by norm_num) (integral_nonneg fun ω => integral_nonneg fun σ => hGxn _)
  have hfin := le_sq_sqrt_add_sqrt_of_forall_pos hA (by positivity) key
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc4 : √(4 * (1 / ((N : ℝ) + 1)) ^ 2) = 2 * (1 / ((N : ℝ) + 1)) := by
    rw [show 4 * (1 / ((N : ℝ) + 1)) ^ 2 = (2 * (1 / ((N : ℝ) + 1))) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [Real.sqrt_mul (by norm_num), h4, hc4] at hfin
  refine (Real.sqrt_le_sqrt hfin).trans ?_
  rw [Real.sqrt_sq (by positivity)]
  linarith

end SpinGlasses
