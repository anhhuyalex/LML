/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFirstMoment
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityBgNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityInterpolation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityPath
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldEnergyNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceCavity

/-!
# Section 5.5: the `B_v`-weighted cavity increment (5.37) integrated along the angle

Talagrand, *Spin Glasses* Vol. I, Section 5.5 (used for Proposition 5.5.2). For the V-statistics
energy, the product `B_s` of (5.36) and a spin observable `g`, the cavity averages of `B_s g` at the
angles `s = π/2` and `s = 0` differ by at most
`Lⁿ D² ν_t(g²)^{1/2} ν_t((R₁₂ - q)²)^{1/2} + K/(N+1) ν_t(g²)^{1/2}`.

* `SpinGlasses.integral_integral_pi_tilted_cavityFieldEnergy_abs_le_sqrt`:
  `ν_{t,s}(|f|) ≤ ν_{t,s}(f²)^{1/2}`;
* `SpinGlasses.abs_sub_cavity_pairTripleWeight_le_card`: the increment with explicit constants,
  (5.37) integrated over `s ∈ [0, π/2]` (`∫ |sin s cos s| = 1/2`) with the comparison (5.38) of
  `ν_{t,s}` with `ν_t`;
* `SpinGlasses.exists_abs_sub_cavity_pairTripleWeight_le`: the same with the constants absorbed into
  `Lⁿ` and `K`, for a general weight `lam ≥ 0`;
* `SpinGlasses.exists_abs_sub_cavityBg_pairTripleWeight_le`: the same with a background angle `φ`
  and a spin law `ρ` (increment from `ψ = φ` to `ψ = π/2`), built on the field-observable bound
  `abs_sub_cavityBg_replicaFieldObservable_le` of `OverlapVarianceCavity`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-- **First moment from second moment for the cavity average.** For a spin observable `f`
and the cavity Gibbs law at angle `s`, `ν_{t,s}(|f|) ≤ ν_{t,s}(f²)^{1/2}`. -/
theorem integral_integral_pi_tilted_cavityFieldEnergy_abs_le_sqrt {N M : ℕ} {R : Type*}
    [Fintype R] {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B)
    (J : Finset (Fin M)) (t q s : ℝ) {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))}
    [IsProbabilityMeasure P] (f : (R → PerceptronSpin N) → ℝ) :
    ∫ p, ∫ σ, |f (fun r => (σ r).1.1)| ∂(Measure.pi fun _ : R =>
        ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) ∂P ≤
      √(∫ p, ∫ σ, f (fun r => (σ r).1.1) ^ 2 ∂(Measure.pi fun _ : R =>
        ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) ∂P) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite f
  have hspin : Measurable fun b : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (R → SmartPathState N M × (Fin M → ℝ)) => fun r : R => (b.2 r).1.1 :=
    measurable_pi_iff.2 fun r => by fun_prop
  have hfm : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (R → SmartPathState N M × (Fin M → ℝ)) => f (fun r => (p.2 r).1.1) :=
    (measurable_of_finite f).comp hspin
  have hprob : ∀ p : SmartPathDisorder N M × (Fin M → ℝ), IsProbabilityMeasure
      (((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergy V J t q s p.1 p.2)) := fun p =>
    isProbabilityMeasure_tilted_cavityFieldEnergy hVm hB J t q s p
  exact integral_integral_pi_tilted_abs_le_sqrt (Ω := SmartPathDisorder N M × (Fin M → ℝ))
    (α := SmartPathState N M × (Fin M → ℝ)) (ι := R)
    (μ := (smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) (P := P)
    (E := fun p x => cavityFieldEnergy V J t q s p.1 p.2 x)
    (measurable_cavityFieldEnergy (N := N) hVm J t q s) hprob
    (G := fun p σ => f (fun r => (σ r).1.1)) hfm (C := C) (fun _ σ => hC _)


/-- **The `B_v`-weighted cavity increment with explicit constants** (5.37), integrated over the
angle `s ∈ [0, π/2]` (`n` replicas, `|J| ≤ 3`, `(M/(N+1)) D ≤ 1`). -/
theorem abs_sub_cavity_pairTripleWeight_le_card {ι : Type*} [Fintype ι]
    {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) {N M : ℕ} {k₀ k₁ k₂ : Fin M} {a b : ι}
    {J : Finset (Fin M)} (hJ : J.card ≤ 3)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold]
    (hstd : ∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)))
    (hint : ∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) (v : ℝ≥0) {t q : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hMD : (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1) (g : (ι → PerceptronSpin N) → ℝ) :
    |𝔼ν⟨pairTripleWeight w J t q (Real.pi / 2) k₀ k₁ k₂ a b p σ *
          g (fun r => (σ r).1.1)⟩[
          p, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q, Real.pi / 2,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
      𝔼ν⟨pairTripleWeight w J t q 0 k₀ k₁ k₂ a b p σ * g (fun r => (σ r).1.1)⟩[
          p, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q, 0,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]| ≤
      (Fintype.card ι * (2 * Fintype.card ι + 1) * 192 *
          Real.exp (6 * Fintype.card ι + 12)) * D ^ 2 *
        √(𝔼ᴿ⟨g (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
            smartPathDisorder Pold v]) *
        √(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
            smartPathDisorder Pold v]) +
      (Fintype.card ι * (2 * Fintype.card ι + 1) * 192 * Real.exp (6 * Fintype.card ι) * D ^ 2) /
          ((N : ℝ) + 1) *
        √(𝔼ᴿ⟨g (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
            smartPathDisorder Pold v]) := by
  classical
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu.abs_le 0 0)
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hc]
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hV := hu.toPairPotential.toField (M := M) c
  have hDV : |c| * M * D ≤ 1 := by
    rw [abs_of_nonneg hc0, hc]
    exact (show 1 / ((N : ℝ) + 1) * M * D = (M : ℝ) / ((N : ℝ) + 1) * D by ring).trans_le hMD
  obtain ⟨Φ', Φ'', C, C', C'', hΦ, hΦf, hΦ'f, hΦ''f⟩ :=
    exists_replicaFieldObservable_pairTriple (R := ι) (N := N) hu k₀ k₁ k₂ a b g
  obtain ⟨Cg, hCg⟩ := exists_abs_le_of_finite g
  have h537 := fun s => abs_deriv_integral_integral_pi_tilted_cavityFieldEnergy_field_le
    (R := ι) hV J ht hq v hstd hint
    (f := fun (x : ι → PerceptronSpin N) (_ : ι → Fin M → ℝ) => g x)
    ((measurable_of_finite g).comp measurable_fst) (fun x _ => hCg x) hΦ
    (A := 16 * D ^ 2) (by positivity) hΦf (fun k _ r x Y => hΦ'f k r x Y)
    (fun k _ r r' x Y => hΦ''f k r r' x Y) Real.HolderConjugate.two_two s
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h537
  -- the angle function
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun s => ∫ p, ∫ σ : ι → SmartPathState N M × (Fin M → ℝ),
      w (cavityFieldVec J t q s p.1 p.2 (σ a) k₀) (cavityFieldVec J t q s p.1 p.2 (σ a) k₁) *
        w (cavityFieldVec J t q s p.1 p.2 (σ b) k₀) (cavityFieldVec J t q s p.1 p.2 (σ b) k₂) *
        g (fun r => (σ r).1.1)
      ∂(Measure.pi fun _ : ι => ((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy (pairFieldEnergy c u) J t q s p.1 p.2))
      ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    ⟨_, rfl⟩
  have hder : ∀ s, HasDerivAt ψ (deriv ψ s) s := fun s => by
    rw [hψ]
    exact (hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_field_eq (R := ι) hV J ht hq v
      hstd hint hΦ s).differentiableAt.hasDerivAt
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℝ → ℝ, X₁ = fun s => ∫ p, ∫ σ : ι → SmartPathState N M × (Fin M → ℝ),
      g (fun r => (σ r).1.1) ^ 2
      ∂(Measure.pi fun _ : ι => ((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy (pairFieldEnergy c u) J t q s p.1 p.2))
      ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    ⟨_, rfl⟩
  obtain ⟨X₃, hX₃⟩ : ∃ X₃ : ℝ → ℝ, X₃ = fun s => ∫ p, ∫ σ : ι → SmartPathState N M × (Fin M → ℝ),
      |g (fun r => (σ r).1.1)|
      ∂(Measure.pi fun _ : ι => ((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy (pairFieldEnergy c u) J t q s p.1 p.2))
      ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℝ → ℝ, X₂ = fun s => ∫ p, ∫ τ : Fin 2 → SmartPathState N M ×
      (Fin M → ℝ), (((∑ i, (((τ 0).1.1.1 i : ℤ) : ℝ) * (((τ 1).1.1.1 i : ℤ) : ℝ)) +
        (((τ 0).1.1.2 : ℤ) : ℝ) * (((τ 1).1.1.2 : ℤ) : ℝ)) / (N + 1) - q) ^ 2
      ∂(Measure.pi fun _ : Fin 2 => ((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy (pairFieldEnergy c u) J t q s p.1 p.2))
      ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    ⟨_, rfl⟩
  have hb : ∀ s, |deriv ψ s| ≤ 2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 1) *
      (J.card * (16 * D ^ 2 * (1 + |c| * M * D) ^ 2 * |Real.sin s * Real.cos s|)) *
      (√(X₁ s) * √(X₂ s) + 1 / ((N : ℝ) + 1) * X₃ s) := fun s => by
    rw [hψ, hX₁, hX₂, hX₃]
    exact h537 s
  -- comparison of the cavity averages with the smart-path averages (Lemma 5.3.3)
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 𝔼ᴿ⟨g (fun r => (σ r).1) ^ 2⟩[ω, σ; ι,
      pairFieldEnergy c u, t, smartPathDisorder Pold v] := ⟨_, rfl⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = 𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy c u, t,
      smartPathDisorder Pold v] := ⟨_, rfl⟩
  rw [← ha₀, ← hr₀]
  have ha0 : 0 ≤ a₀ := by
    rw [ha₀]; exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hr0 : 0 ≤ r₀ := by
    rw [hr₀]; exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hJc : (J.card : ℝ) ≤ 3 := by exact_mod_cast hJ
  have hX3 : |c| * J.card * M * D ≤ 3 := by
    calc |c| * J.card * M * D = (J.card : ℝ) * (|c| * M * D) := by ring
      _ ≤ 3 * 1 := mul_le_mul hJc hDV (by positivity) (by norm_num)
      _ = 3 := by norm_num
  have hn0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hexp1 : 2 * (Fintype.card ι : ℝ) * (2 * |c| * J.card * M * D) ≤ 12 * Fintype.card ι := by
    have : 2 * (Fintype.card ι : ℝ) * (2 * |c| * J.card * M * D) =
        4 * Fintype.card ι * (|c| * J.card * M * D) := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hX3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hn0)]
  have hexp2 : 2 * (Fintype.card (Fin 2) : ℝ) * (2 * |c| * J.card * M * D) ≤ 24 := by
    rw [Fintype.card_fin]
    push_cast
    nlinarith [hX3]
  have hX₁b : ∀ s, X₁ s ≤ Real.exp (12 * Fintype.card ι) * a₀ := fun s => by
    have h := integral_integral_pi_tilted_cavity_pairFieldEnergy_le_exp_mul hu.toPairPotential c J
      t q s v (R := ι) (Pold := Pold) (fun σ => g σ ^ 2) (fun σ => sq_nonneg _)
    rw [hX₁, ha₀]
    exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexp1) (by rw [← ha₀]; exact ha0))
  have hX₂b : ∀ s, X₂ s ≤ Real.exp 24 * r₀ := fun s => by
    have h := integral_integral_pi_tilted_cavity_pairFieldEnergy_le_exp_mul hu.toPairPotential c J
      t q s v (R := Fin 2) (Pold := Pold)
      (fun σ : Fin 2 → PerceptronSpin N => (((∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) +
        (((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ)) / (N + 1) - q) ^ 2) (fun σ => sq_nonneg _)
    rw [hX₂, hr₀]
    exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexp2) (by rw [← hr₀]; exact hr0))
  have hX₃b : ∀ s, X₃ s ≤ √(X₁ s) := fun s => by
    rw [hX₁, hX₃]
    exact integral_integral_pi_tilted_cavityFieldEnergy_abs_le_sqrt hV.measurable
      (fun S => hV.le S) J t q s g
  -- the bracket of (5.37) is bounded uniformly in the angle
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card ι := ⟨_, rfl⟩
  rw [← hn] at hb hX₁b ⊢
  have hn0' : 0 ≤ n := by rw [hn]; exact hn0
  have e1 : √(Real.exp (12 * n)) = Real.exp (6 * n) := by
    rw [← Real.exp_half]; congr 1; ring
  have e2 : √(Real.exp 24) = Real.exp 12 := by
    rw [← Real.exp_half]; congr 1; ring
  have hs1 : ∀ s, √(X₁ s) ≤ Real.exp (6 * n) * √a₀ := fun s => by
    refine (Real.sqrt_le_sqrt (hX₁b s)).trans_eq ?_
    rw [Real.sqrt_mul (Real.exp_pos _).le, e1]
  have hs2 : ∀ s, √(X₂ s) ≤ Real.exp 12 * √r₀ := fun s => by
    refine (Real.sqrt_le_sqrt (hX₂b s)).trans_eq ?_
    rw [Real.sqrt_mul (Real.exp_pos _).le, e2]
  have hX₃0 : ∀ s, 0 ≤ X₃ s := fun s => by
    rw [hX₃]; exact integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _
  have hbr : ∀ s, √(X₁ s) * √(X₂ s) + 1 / ((N : ℝ) + 1) * X₃ s ≤
      Real.exp (6 * n) * Real.exp 12 * √a₀ * √r₀ + c * (Real.exp (6 * n) * √a₀) := fun s => by
    have h1 := mul_le_mul (hs1 s) (hs2 s) (Real.sqrt_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left ((hX₃b s).trans (hs1 s)) hc0
    rw [← hc] at *
    linarith
  have hbr0 : ∀ s, 0 ≤ √(X₁ s) * √(X₂ s) + 1 / ((N : ℝ) + 1) * X₃ s := fun s => by
    have := hX₃0 s
    positivity
  obtain ⟨Bm, hBm⟩ : ∃ Bm : ℝ, Bm = Real.exp (6 * n) * Real.exp 12 * √a₀ * √r₀ +
      c * (Real.exp (6 * n) * √a₀) := ⟨_, rfl⟩
  have hKd : ∀ s ∈ Set.Icc 0 (Real.pi / 2), |deriv ψ s| ≤
      (2 * n * (2 * n + 1) * (192 * D ^ 2) * Bm) * (Real.sin s * Real.cos s) := by
    intro s hs
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hs.1
      (hs.2.trans (by linarith [Real.pi_pos]))
    have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
    have hsc : 0 ≤ Real.sin s * Real.cos s := mul_nonneg hsin hcos
    have hDV2 : (1 + |c| * M * D) ^ 2 ≤ 4 := by
      have h0 : 0 ≤ |c| * M * D := by positivity
      nlinarith
    have hJp : (J.card : ℝ) * (16 * D ^ 2 * (1 + |c| * M * D) ^ 2 *
        |Real.sin s * Real.cos s|) ≤ 192 * D ^ 2 * (Real.sin s * Real.cos s) := by
      rw [abs_of_nonneg hsc]
      have h16 : 0 ≤ 16 * D ^ 2 * (Real.sin s * Real.cos s) := by positivity
      calc (J.card : ℝ) * (16 * D ^ 2 * (1 + |c| * M * D) ^ 2 * (Real.sin s * Real.cos s))
          = (J.card : ℝ) * ((1 + |c| * M * D) ^ 2 * (16 * D ^ 2 * (Real.sin s * Real.cos s))) := by
            ring
        _ ≤ 3 * (4 * (16 * D ^ 2 * (Real.sin s * Real.cos s))) :=
            mul_le_mul hJc (mul_le_mul hDV2 le_rfl h16 (by norm_num)) (by positivity)
              (by norm_num)
        _ = _ := by ring
    have hT : 0 ≤ 2 * n * (2 * n + 1) := by positivity
    refine (hb s).trans ?_
    have := mul_le_mul (mul_le_mul_of_nonneg_left hJp hT) ((hbr s).trans_eq hBm.symm)
      (hbr0 s) (by positivity)
    refine this.trans_eq ?_
    ring
  have hmain := Real.abs_sub_le_half_of_abs_deriv_le hder hKd
  rw [hψ] at hmain
  refine hmain.trans_eq ?_
  rw [hBm, Real.exp_add, hc]
  ring


/-- The constant of (5.37) is at most `Lⁿ`, `L = 192 e¹² · 4 e⁶`. -/
theorem pairTripleConst_le_pow (n : ℕ) :
    (n : ℝ) * (2 * n + 1) * 192 * Real.exp (6 * n + 12) ≤
      (192 * Real.exp 12 * (4 * Real.exp 6)) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ 192 * Real.exp 12 := by
      have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 12)
      linarith
    have h2 : (192 * Real.exp 12) ≤ (192 * Real.exp 12) ^ n := le_self_pow₀ h1 hn.ne'
    have h3 : (n : ℝ) * (2 * n + 1) ≤ 4 ^ n := by
      exact_mod_cast nat_mul_two_mul_add_one_le_four_pow n
    have h4 : Real.exp (6 * n + 12) = Real.exp 12 * Real.exp 6 ^ n := by
      rw [Real.exp_add, mul_comm, ← Real.exp_nat_mul]
      ring_nf
    rw [mul_pow, h4]
    calc (n : ℝ) * (2 * n + 1) * 192 * (Real.exp 12 * Real.exp 6 ^ n)
        = ((n : ℝ) * (2 * n + 1)) * (192 * Real.exp 12) * Real.exp 6 ^ n := by ring
      _ ≤ 4 ^ n * (192 * Real.exp 12) * Real.exp 6 ^ n := by gcongr
      _ = (192 * Real.exp 12) * (4 ^ n * Real.exp 6 ^ n) := by ring
      _ ≤ (192 * Real.exp 12) ^ n * (4 ^ n * Real.exp 6 ^ n) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow]

/-- **Lemma 5.3.2, (5.37), integrated over the angle, for the observable `B_s g`.** For the
V-statistics energy, a set `J` of at most three removed constraints (in the application
`J = {k₀, k₁, k₂}`), the product `B_s` of (5.36) and a spin observable `g` (in the application
`g = ε_a ε_b F`), the cavity averages of `B_s g` at `s = π/2` (`v = 0`) and at `s = 0` (`v = 1`,
which is `ν_t(B_1 g)` by (5.34)) differ by at most
`Lⁿ D² ν_t(g²)^{1/2} ν_t((R₁₂ - q)²)^{1/2} + K/(N+1) ν_t(g²)^{1/2}`; the averages on the right
are over `ν_t`, not over the deleted system.
Proof: `abs_sub_cavity_pairTripleWeight_le_card`, with `g` replaced by `lam * g`. -/
theorem exists_abs_sub_cavity_pairTripleWeight_le :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → ∀ n : ℕ, ∃ Kc : ℝ, 0 ≤ Kc ∧
      ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n → ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {a b : ι}
      {J : Finset (Fin M)}, J.card ≤ 3 →
      ∀ {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold],
      (∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ))) →
      (∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0) {t q : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 →
      ∀ {lam : ℝ}, 0 ≤ lam → ∀ g : (ι → PerceptronSpin N) → ℝ,
      |𝔼ν⟨lam * pairTripleWeight w J t q (Real.pi / 2) k₀ k₁ k₂ a b p σ *
            g (fun r => (σ r).1.1)⟩[
            p, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q, Real.pi / 2,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
        𝔼ν⟨lam * pairTripleWeight w J t q 0 k₀ k₁ k₂ a b p σ * g (fun r => (σ r).1.1)⟩[
            p, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q, 0,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]| ≤
        lam * (L ^ n * D ^ 2 *
          √(𝔼ᴿ⟨g (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
              smartPathDisorder Pold v]) *
          √(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
              smartPathDisorder Pold v]) +
        Kc / ((N : ℝ) + 1) *
          √(𝔼ᴿ⟨g (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
              smartPathDisorder Pold v])) := by
  refine ⟨192 * Real.exp 12 * (4 * Real.exp 6), by positivity,
    fun {u w w₁ w₂ w₁₁ w₁₂ w₂₂ D} hu n => ?_⟩
  refine ⟨n * (2 * n + 1) * 192 * Real.exp (6 * n) * D ^ 2, by
    have := (abs_nonneg (w 0 0)).trans (hu.abs_partial_le 0 0)
    positivity, ?_⟩
  intro ι _ hcard N M k₀ k₁ k₂ a b J hJ Pold _ hstd hint v t q ht hq hMD lam hlam g
  have h := abs_sub_cavity_pairTripleWeight_le_card hu (k₀ := k₀) (k₁ := k₁) (k₂ := k₂) (a := a)
    (b := b) hJ hstd hint v ht hq hMD (fun σ => lam * g σ)
  have e : ∀ x y : ℝ, lam * x * y = x * (lam * y) := fun x y => by ring
  simp only [e]
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 𝔼ᴿ⟨g (fun r => (σ r).1) ^ 2⟩[ω, σ; ι,
      pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t, smartPathDisorder Pold v] := ⟨_, rfl⟩
  have hl : 𝔼ᴿ⟨(lam * g (fun r => (σ r).1)) ^ 2⟩[ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u,
      t, smartPathDisorder Pold v] = lam ^ 2 * a₀ := by
    rw [ha₀]
    simp only [mul_pow, integral_const_mul]
  rw [hl, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam, hcard] at h
  rw [← ha₀]
  refine h.trans ?_
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  have hCL := pairTripleConst_le_pow n
  have hs0 : 0 ≤ √a₀ * √(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
      smartPathDisorder Pold v]) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCL hlam) (mul_nonneg hD2 hs0)]

/-- **Lemma 5.3.2, (5.37), with a background angle and a spin law, integrated over the angle, for
the observable `B_s g`.** For the V-statistics energy, a set `J` of at most three removed
constraints (in the application `J = {k₀, k₁, k₂}`), a finite nonzero spin law `ρ`, any real
background angle `φ`, the product `B_s` of (5.36) and a spin observable `g`, the cavity averages of
`lam · B_s g` at `ψ = π/2` on `J` and at `ψ = φ` (the interpolating system itself; the weight is
then `B_1`, by (5.34)) differ by at most
`lam (Lⁿ D² ν(g²)^{1/2} ν((R₁₂ - q)²)^{1/2} + K/(N+1) ν(g²)^{1/2})`, where `ν` is the spin
marginal of the interpolating system.  Proof: `abs_sub_cavityBg_replicaFieldObservable_le` for the
observable `B_s (lam g)` (`exists_replicaFieldObservable_pairTriple`, `A = 16 D²`), with the
constants absorbed into `Lⁿ` and `K`. -/
theorem exists_abs_sub_cavityBg_pairTripleWeight_le :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → ∀ n : ℕ, ∃ Kc : ℝ, 0 ≤ Kc ∧
      ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n → ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {a b : ι}
      {J : Finset (Fin M)}, J.card ≤ 3 →
      ∀ {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold],
      (∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ))) →
      (∀ k ∈ J, ∀ i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0)
      {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {t q φ : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 →
      ∀ {lam : ℝ}, 0 ≤ lam → ∀ g : (ι → PerceptronSpin N) → ℝ,
      |𝔼νBg⟨lam * (w (cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ a) k₀)
              (cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ a) k₁) *
            w (cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ b) k₀)
              (cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ b) k₂)) *
          g (fun r => (σ r).1.1)⟩[p, σ; ρ, ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J,
          t, q, φ, (Real.pi / 2),
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
        𝔼νBg⟨lam * (w (cavityFieldVecBg J t q φ φ p.1 p.2 (σ a) k₀)
              (cavityFieldVecBg J t q φ φ p.1 p.2 (σ a) k₁) *
            w (cavityFieldVecBg J t q φ φ p.1 p.2 (σ b) k₀)
              (cavityFieldVecBg J t q φ φ p.1 p.2 (σ b) k₂)) *
          g (fun r => (σ r).1.1)⟩[p, σ; ρ, ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J,
          t, q, φ, φ,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]| ≤
        lam * (L ^ n * D ^ 2 *
          √(𝔼ρ⟨g (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) *
          √(𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) +
        Kc / ((N : ℝ) + 1) *
          √(𝔼ρ⟨g (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
              (smartPathDisorder Pold v).prod
                (Measure.pi fun _ : Fin M => gaussianReal 0 1)])) := by
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = max 1 (384 * Real.pi * Real.exp 12) := ⟨_, rfl⟩
  have hK₀1 : 1 ≤ K₀ := by rw [hK₀]; exact le_max_left _ _
  have hK₀2 : 384 * Real.pi * Real.exp 12 ≤ K₀ := by rw [hK₀]; exact le_max_right _ _
  refine ⟨4 * K₀ * Real.exp 6, by positivity,
    fun {u w w₁ w₂ w₁₁ w₁₂ w₂₂ D} hu n => ?_⟩
  refine ⟨384 * Real.pi * ((n : ℝ) * (2 * n + 1)) * Real.exp (6 * n) * D ^ 2, by positivity, ?_⟩
  intro ι _ hcard N M k₀ k₁ k₂ a b J hJ Pold _ hstd hint v ρ _ _ t q φ ht hq hMD lam hlam g
  subst hcard
  obtain ⟨Φ', Φ'', C, C', C'', hΦ, hΦf, hΦ'f, hΦ''f⟩ :=
    exists_replicaFieldObservable_pairTriple (R := ι) (N := N) hu k₀ k₁ k₂ a b
      (fun σ => lam * g σ)
  have h := abs_sub_cavityBg_replicaFieldObservable_le hu.toPairPotential hJ hstd hint v
    (ρ := ρ) (t := t) (q := q) (φ := φ) ht hq hMD (fun σ => lam * g σ) hΦ
    (A := 16 * D ^ 2) (by positivity) (fun x Y => by simpa using hΦf x Y)
    (fun k _ r x Y => by simpa using hΦ'f k r x Y)
    (fun k _ r r' x Y => by simpa using hΦ''f k r r' x Y)
  have e : ∀ x y z : ℝ, lam * (x * y) * z = x * y * (lam * z) := fun x y z => by ring
  simp only [e]
  refine (le_of_eq rfl).trans (h.trans ?_)
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = 𝔼ρ⟨g (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
      fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
      (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = 𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
      fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
      (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := ⟨_, rfl⟩
  have hl : 𝔼ρ⟨(fun σ : ι → PerceptronSpin N => lam * g σ) (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
      fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
      (smartPathDisorder Pold v).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)] = lam ^ 2 * A₁ := by
    rw [hA₁]
    simp only [mul_pow, integral_const_mul]
  rw [hl, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam]
  rw [← hA₂]
  rw [← hA₁]
  have habs := mul_natCast_mul_two_mul_add_one_mul_exp_le_pow hK₀1 (Fintype.card ι)
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  have hs0 : 0 ≤ √A₁ * √A₂ := by positivity
  calc Real.pi * (2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 1) * (12 * (16 * D ^ 2)) *
        (Real.exp (6 * Fintype.card ι) * (lam * √A₁) * (Real.exp 12 * √A₂) +
          1 / ((N : ℝ) + 1) * (Real.exp (6 * Fintype.card ι) * (lam * √A₁))))
      = lam * ((384 * Real.pi * Real.exp 12 * ((Fintype.card ι : ℝ) * (2 * Fintype.card ι + 1)) *
          Real.exp (6 * Fintype.card ι)) * D ^ 2 * (√A₁ * √A₂) +
        384 * Real.pi * ((Fintype.card ι : ℝ) * (2 * Fintype.card ι + 1)) *
          Real.exp (6 * Fintype.card ι) * D ^ 2 / ((N : ℝ) + 1) * √A₁) := by ring
    _ ≤ lam * ((4 * K₀ * Real.exp 6) ^ Fintype.card ι * D ^ 2 * (√A₁ * √A₂) +
        384 * Real.pi * ((Fintype.card ι : ℝ) * (2 * Fintype.card ι + 1)) *
          Real.exp (6 * Fintype.card ι) * D ^ 2 / ((N : ℝ) + 1) * √A₁) := by
        refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hlam
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hD2) hs0
        calc 384 * Real.pi * Real.exp 12 * ((Fintype.card ι : ℝ) * (2 * Fintype.card ι + 1)) *
              Real.exp (6 * Fintype.card ι)
            ≤ K₀ * ((Fintype.card ι : ℝ) * (2 * Fintype.card ι + 1)) *
              Real.exp (6 * Fintype.card ι) := by gcongr
          _ ≤ _ := habs
    _ = _ := by ring

end SpinGlasses
