/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtAddSq
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityDerivativeBound
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityPath
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceEndpoints

/-!
# Section 5.5, second part: the cavity bound (5.35) integrated over the angle

Talagrand, *Spin Glasses* Vol. I, Section 5.5, the use of Lemma 5.3.2 in the proof of
Proposition 5.5.2.

* `SpinGlasses.exists_abs_sub_cavity_spin_le`: for the V-statistics energy and any observable `g`
  of the spins of `n` replicas, `|ν_{t,0}(g) - ν_t(g)| ≤ Lⁿ (αD)² ν_t(g²)^{1/2}
  ν_t((R₁₂ - q)²)^{1/2} + K/(N+1) ν_t(g²)^{1/2}` ((5.35) integrated over `s ∈ [0, π/2]`, with
  Lemma 5.3.3 to compare `ν_{t,s}` with the smart-path average `ν_t`);
* `SpinGlasses.integral_integral_pi_smartPathFieldEnergy_abs_le_sqrt`: `E⟨|f|⟩ ≤ E⟨f²⟩^{1/2}` for
  the smart-path Gibbs measures;
* `SpinGlasses.abs_deriv_arith_cavity_spin`, `SpinGlasses.six_mul_sq_mul_exp_le_pow`,
  `SpinGlasses.cavity_spin_final`: the real arithmetic of the proof.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-- **The arithmetic of (5.35) integrated.** The bound `4 sc n² (|J| a²) (√X₁ √X₂ + ε X₃)` with
`|J| ≤ 3`, `a ≤ 1`, `X₁ ≤ e^{12n} A₁`, `X₂ ≤ e^{24} A₂`, `X₃ ≤ e^{12n} √A₁` is at most
`sc (12 n² e^{6n+12} a² √A₁ √A₂ + 12 n² e^{12n} ε √A₁)`. -/
theorem abs_deriv_arith_cavity_spin {n : ℕ} {cJ a ε sc X₁ X₂ X₃ A₁ A₂ : ℝ} (hcJ0 : 0 ≤ cJ)
    (hcJ : cJ ≤ 3) (ha0 : 0 ≤ a) (ha : a ≤ 1) (hε : 0 ≤ ε) (hsc : 0 ≤ sc)
    (hX₁ : X₁ ≤ Real.exp (12 * n) * A₁) (hX₂ : X₂ ≤ Real.exp 24 * A₂)
    (hX₃ : X₃ ≤ Real.exp (12 * n) * √A₁) :
    4 * sc * (n : ℝ) ^ 2 * (cJ * a ^ 2) * (√X₁ * √X₂ + ε * X₃) ≤
      sc * (12 * (n : ℝ) ^ 2 * Real.exp (6 * n + 12) * a ^ 2 * √A₁ * √A₂ +
        12 * (n : ℝ) ^ 2 * Real.exp (12 * n) * ε * √A₁) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e6 : √(Real.exp (12 * n)) = Real.exp (6 * n) := by
    rw [← Real.exp_half]; congr 1; ring
  have e12 : √(Real.exp 24) = Real.exp 12 := by
    rw [← Real.exp_half]; congr 1; ring
  have h1 : √X₁ ≤ Real.exp (6 * n) * √A₁ := by
    refine (Real.sqrt_le_sqrt hX₁).trans_eq ?_
    rw [Real.sqrt_mul (Real.exp_pos _).le, e6]
  have h2 : √X₂ ≤ Real.exp 12 * √A₂ := by
    refine (Real.sqrt_le_sqrt hX₂).trans_eq ?_
    rw [Real.sqrt_mul (Real.exp_pos _).le, e12]
  have h12 : √X₁ * √X₂ ≤ (Real.exp (6 * n) * √A₁) * (Real.exp 12 * √A₂) :=
    mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
  have hexp : Real.exp (6 * n) * Real.exp 12 = Real.exp (6 * n + 12) := (Real.exp_add _ _).symm
  have hsum : √X₁ * √X₂ + ε * X₃ ≤
      Real.exp (6 * n + 12) * (√A₁ * √A₂) + ε * (Real.exp (12 * n) * √A₁) := by
    refine add_le_add (h12.trans_eq (by rw [← hexp]; ring)) (mul_le_mul_of_nonneg_left hX₃ hε)
  have hpre : 0 ≤ 4 * sc * (n : ℝ) ^ 2 * (cJ * a ^ 2) := by positivity
  have hmain := mul_le_mul_of_nonneg_left hsum hpre
  refine hmain.trans ?_
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha0 ha
  have hE1 : 0 ≤ Real.exp (6 * n + 12) * (√A₁ * √A₂) := by positivity
  have hE2 : 0 ≤ ε * (Real.exp (12 * n) * √A₁) := by positivity
  have hq : 4 * sc * (n : ℝ) ^ 2 * (cJ * a ^ 2) ≤ 4 * sc * (n : ℝ) ^ 2 * (3 * a ^ 2) := by
    gcongr
  have hq2 : 4 * sc * (n : ℝ) ^ 2 * (cJ * a ^ 2) ≤ 4 * sc * (n : ℝ) ^ 2 * 3 := by
    calc _ ≤ 4 * sc * (n : ℝ) ^ 2 * (3 * 1) := by gcongr
      _ = _ := by ring
  calc 4 * sc * (n : ℝ) ^ 2 * (cJ * a ^ 2) * (Real.exp (6 * n + 12) * (√A₁ * √A₂) +
        ε * (Real.exp (12 * n) * √A₁))
      = 4 * sc * (n : ℝ) ^ 2 * (cJ * a ^ 2) * (Real.exp (6 * n + 12) * (√A₁ * √A₂)) +
        4 * sc * (n : ℝ) ^ 2 * (cJ * a ^ 2) * (ε * (Real.exp (12 * n) * √A₁)) := by ring
    _ ≤ 4 * sc * (n : ℝ) ^ 2 * (3 * a ^ 2) * (Real.exp (6 * n + 12) * (√A₁ * √A₂)) +
        4 * sc * (n : ℝ) ^ 2 * 3 * (ε * (Real.exp (12 * n) * √A₁)) :=
      add_le_add (mul_le_mul_of_nonneg_right hq hE1) (mul_le_mul_of_nonneg_right hq2 hE2)
    _ = _ := by ring

/-- `6 n² e^{6n+12} ≤ (24 e^{18})ⁿ`: the polynomial factor is absorbed in the `n`-th power. -/
theorem six_mul_sq_mul_exp_le_pow (n : ℕ) :
    6 * (n : ℝ) ^ 2 * Real.exp (6 * n + 12) ≤ (24 * Real.exp 18) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have h1 : (n : ℝ) ^ 2 ≤ 4 ^ n := by
      have : n < 2 ^ n := Nat.lt_two_pow_self
      have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast this.le
      calc (n : ℝ) ^ 2 ≤ (2 ^ n) ^ 2 := by gcongr
        _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h6 : (6 : ℝ) ≤ 6 ^ n := le_self_pow₀ (by norm_num) hn.ne'
    have h12 : Real.exp 12 ≤ Real.exp (12 * n) :=
      Real.exp_le_exp.2 (by nlinarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n)])
    have e1 : Real.exp (6 * n + 12) = Real.exp (6 * n) * Real.exp 12 := Real.exp_add _ _
    have e2 : (24 * Real.exp 18) ^ n = 6 ^ n * 4 ^ n * Real.exp (6 * n) * Real.exp (12 * n) := by
      rw [mul_pow, ← Real.exp_nat_mul, show (24 : ℝ) = 6 * 4 by norm_num, mul_pow,
        show ((n : ℝ) * 18) = 6 * n + 12 * n by ring, Real.exp_add]
      ring
    rw [e1, e2]
    calc 6 * (n : ℝ) ^ 2 * (Real.exp (6 * n) * Real.exp 12)
        = (6 * (n : ℝ) ^ 2) * Real.exp (6 * n) * Real.exp 12 := by ring
      _ ≤ (6 ^ n * 4 ^ n) * Real.exp (6 * n) * Real.exp (12 * n) := by
        gcongr
      _ = _ := by ring

/-- The closing arithmetic of `exists_abs_sub_cavity_spin_le`. -/
theorem cavity_spin_final (n : ℕ) {a m s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    (12 * (n : ℝ) ^ 2 * Real.exp (6 * n + 12) * a ^ 2 * s₁ * s₂ +
        12 * (n : ℝ) ^ 2 * Real.exp (12 * n) * (1 / m) * s₁) / 2 ≤
      (24 * Real.exp 18) ^ n * a ^ 2 * s₁ * s₂ + 6 * (n : ℝ) ^ 2 * Real.exp (12 * n) / m * s₁ := by
  have hL := six_mul_sq_mul_exp_le_pow n
  have h : 0 ≤ a ^ 2 * s₁ * s₂ := by positivity
  calc (12 * (n : ℝ) ^ 2 * Real.exp (6 * n + 12) * a ^ 2 * s₁ * s₂ +
        12 * (n : ℝ) ^ 2 * Real.exp (12 * n) * (1 / m) * s₁) / 2
      = (6 * (n : ℝ) ^ 2 * Real.exp (6 * n + 12)) * (a ^ 2 * s₁ * s₂) +
        6 * (n : ℝ) ^ 2 * Real.exp (12 * n) / m * s₁ := by ring
    _ ≤ (24 * Real.exp 18) ^ n * (a ^ 2 * s₁ * s₂) +
        6 * (n : ℝ) ^ 2 * Real.exp (12 * n) / m * s₁ := by gcongr
    _ = _ := by ring

/-- **Cauchy–Schwarz for the smart-path average:** `E⟨|f|⟩ ≤ E⟨f²⟩^{1/2}` for a spin observable,
a probability law `P` of the disorder and the smart-path Gibbs measures of a field energy
bounded above. -/
theorem integral_integral_pi_smartPathFieldEnergy_abs_le_sqrt {N M : ℕ} {R : Type*} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B) (t : ℝ)
    (P : Measure (SmartPathDisorder N M)) [IsProbabilityMeasure P]
    (f : (R → PerceptronSpin N) → ℝ) :
    ∫ ω, ∫ σ : R → SmartPathState N M, |f (fun r => (σ r).1)|
      ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathFieldEnergy V t ω)) ∂P ≤
    √(∫ ω, ∫ σ : R → SmartPathState N M, f (fun r => (σ r).1) ^ 2
      ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathFieldEnergy V t ω)) ∂P) := by
  refine le_sqrt_of_forall_pos_le_half_mul_add_inv
    (integral_nonneg fun ω => integral_nonneg fun σ => sq_nonneg _) fun θ hθ => ?_
  have hpt : ∀ x : ℝ, |x| ≤ (θ * x ^ 2 + θ⁻¹) / 2 := fun x => by
    have := mul_le_half_mul_add_inv_mul (t := θ) (a := |x|) (b := 1) hθ
    simpa [sq_abs] using this
  have hinner : ∀ ω : SmartPathDisorder N M, ∫ σ : R → SmartPathState N M,
      |f (fun r => (σ r).1)| ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted
        (smartPathFieldEnergy V t ω)) ≤
      (θ * ∫ σ : R → SmartPathState N M, f (fun r => (σ r).1) ^ 2
        ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathFieldEnergy V t ω)) +
        θ⁻¹) / 2 := by
    intro ω
    have := isProbabilityMeasure_tilted_smartPathFieldEnergy (μ := smartPathBase N M) hV hB ω t
    have hi := integrable_spin_pi_smartPathFieldEnergy (smartPathFieldEnergy V t ω)
      (smartPathBase N M) (fun s : R → PerceptronSpin N => f s ^ 2) (R := R)
    have h := integral_mono (integrable_spin_pi_smartPathFieldEnergy (smartPathFieldEnergy V t ω)
      (smartPathBase N M) (fun s : R → PerceptronSpin N => |f s|) (R := R))
      (g := fun σ : R → SmartPathState N M => (θ * f (fun r => (σ r).1) ^ 2 + θ⁻¹) / 2)
      (((hi.const_mul θ).add (integrable_const θ⁻¹)).div_const 2)
      (fun σ => hpt _)
    rw [integral_div, integral_add (hi.const_mul θ) (integrable_const _), integral_const_mul]
      at h
    simpa using h
  have hi := integrable_integral_pi_smartPathFieldEnergy (R := R) hV hB t P
    (fun s : R → PerceptronSpin N => f s ^ 2)
  have h := integral_mono_of_nonneg (μ := P) (ae_of_all _ fun ω => integral_nonneg fun σ =>
    abs_nonneg _) (g := fun ω => (θ * ∫ σ : R → SmartPathState N M, f (fun r => (σ r).1) ^ 2
        ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathFieldEnergy V t ω)) +
        θ⁻¹) / 2)
    (((hi.const_mul θ).add (integrable_const θ⁻¹)).div_const 2) (ae_of_all _ hinner)
  rw [integral_div, integral_add (hi.const_mul θ) (integrable_const _), integral_const_mul] at h
  simpa using h

/-- **Lemma 5.3.2, (5.35), integrated over the angle, for a spin observable `g`.** With `J` of
at most three constraints, the cavity average of `g` at `s = π/2` differs from its value at `s = 0`
(which is `ν_t(g)`, (5.34)) by at most
`Lⁿ (αD)² ν_t(g²)^{1/2} ν_t((R₁₂ - q)²)^{1/2} + K/(N+1) ν_t(g²)^{1/2}`, `α = M/(N+1)`.
Proof: `abs_deriv_integral_integral_pi_tilted_cavityFieldEnergy_le` (`p₁ = p₂ = 2`),
`∫₀^{π/2} sin s cos s ds = 1/2` and the comparison of `ν_{t,s}` with `ν_t` of Lemma 5.3.3. -/
theorem exists_abs_sub_cavity_spin_le :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D → ∀ n : ℕ,
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ {N M : ℕ} {J : Finset (Fin M)}, J.card ≤ 3 →
      ∀ {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold],
      (∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ))) →
      (∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0) {t q : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 →
      ∀ g : (ι → PerceptronSpin N) → ℝ,
      |𝔼ν⟨g (fun r => (σ r).1.1)⟩[p, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q,
            Real.pi / 2,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
        𝔼ν⟨g (fun r => (σ r).1.1)⟩[p, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q, 0,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]| ≤
        L ^ n * ((M : ℝ) / ((N : ℝ) + 1) * D) ^ 2 *
          √(𝔼ᴿ⟨g (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
              smartPathDisorder Pold v]) *
          √(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
              smartPathDisorder Pold v]) +
        Kc / ((N : ℝ) + 1) *
          √(𝔼ᴿ⟨g (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
              smartPathDisorder Pold v]) := by
  refine ⟨24 * Real.exp 18, by positivity, fun {u w w₁ D} hu n =>
    ⟨6 * (n : ℝ) ^ 2 * Real.exp (12 * n), by positivity, ?_⟩⟩
  intro ι _ hn N M J hJ Pold _ hPold hint v t q ht hq hMD g
  subst hn
  let _ : LinearOrder ι :=
    LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hD : 0 ≤ D := hu.D_nonneg
  have hc0 : 0 < 1 / ((N : ℝ) + 1) := by positivity
  have hP : IsProbabilityMeasure (smartPathDisorder Pold v) := by
    rw [smartPathDisorder_eq]; infer_instance
  have hV := hu.toField (M := M) (1 / ((N : ℝ) + 1))
  have ha : |1 / ((N : ℝ) + 1)| * M * D = (M : ℝ) / ((N : ℝ) + 1) * D := by
    rw [abs_of_pos hc0]; ring
  have ha0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) * D := by positivity
  have hgm : Measurable g := measurable_of_finite g
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite g
  have hCa : ∀ σ, |g σ| ≤ C := hC
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun s => ∫ p, ∫ σ, g (fun r => (σ r).1.1)
      ∂(Measure.pi fun _ : ι => ((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) J t q s p.1 p.2))
      ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    ⟨_, rfl⟩
  have hder : ∀ s, HasDerivAt ψ (deriv ψ s) s := fun s => by
    rw [hψ]
    exact (hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_eq hV J ht hq v hPold hint
      hgm hCa s).differentiableAt.hasDerivAt
  have hb := fun s => abs_deriv_integral_integral_pi_tilted_cavityFieldEnergy_le hV J ht hq v
    hPold hint hgm hCa Real.HolderConjugate.two_two s
  rw [← hψ] at hb
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, ha] at hb
  have hcJ0 : (0 : ℝ) ≤ #J := Nat.cast_nonneg _
  have hcJ : (#J : ℝ) ≤ 3 := by exact_mod_cast hJ
  have hexpo : ∀ m : ℝ, 0 ≤ m → 2 * m * (2 * |1 / ((N : ℝ) + 1)| * #J * M * D) ≤ 4 * m * 3 := by
    intro m hm
    have : 2 * m * (2 * |1 / ((N : ℝ) + 1)| * #J * M * D) =
        4 * m * (#J * (|1 / ((N : ℝ) + 1)| * M * D)) := by ring
    rw [this, ha]
    have : (#J : ℝ) * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 3 * 1 :=
      mul_le_mul hcJ hMD ha0 (by norm_num)
    nlinarith
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = ∫ ω, ∫ σ : ι → SmartPathState N M,
      g (fun r => (σ r).1) ^ 2 ∂(Measure.pi fun _ : ι => (smartPathBase N M).tilted
        (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω))
      ∂smartPathDisorder Pold v := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = ∫ ω, ∫ τ : Fin 2 → SmartPathState N M,
      ((∑ i, (((τ 0).1.1 i : ℤ) : ℝ) * (((τ 1).1.1 i : ℤ) : ℝ) +
        (((τ 0).1.2 : ℤ) : ℝ) * (((τ 1).1.2 : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) ^ 2
      ∂(Measure.pi fun _ : Fin 2 => (smartPathBase N M).tilted
        (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω))
      ∂smartPathDisorder Pold v := ⟨_, rfl⟩
  have hA₁0 : 0 ≤ A₁ := by
    rw [hA₁]; exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hA₂0 : 0 ≤ A₂ := by
    rw [hA₂]; exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hE1 : Real.exp (2 * (Fintype.card ι : ℝ) * (2 * |1 / ((N : ℝ) + 1)| * #J * M * D)) ≤
      Real.exp (12 * (Fintype.card ι : ℝ)) :=
    Real.exp_le_exp.2 (by linarith [hexpo (Fintype.card ι) (Nat.cast_nonneg _)])
  have hE2 : Real.exp (2 * (Fintype.card (Fin 2) : ℝ) * (2 * |1 / ((N : ℝ) + 1)| * #J * M * D)) ≤
      Real.exp 24 :=
    Real.exp_le_exp.2 (by
      have := hexpo (Fintype.card (Fin 2)) (Nat.cast_nonneg _)
      simp only [Fintype.card_fin, Nat.cast_ofNat] at this ⊢
      linarith)
  have hX₁ := fun s => (integral_integral_pi_tilted_cavity_pairFieldEnergy_le_exp_mul (R := ι) hu
    (1 / ((N : ℝ) + 1)) J t q s v (Pold := Pold) (fun σ => g σ ^ 2) (fun σ => sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hE1 (integral_nonneg fun _ => integral_nonneg fun _ =>
      sq_nonneg _))
  have hX₂ := fun s => (integral_integral_pi_tilted_cavity_pairFieldEnergy_le_exp_mul (R := Fin 2)
    hu (1 / ((N : ℝ) + 1)) J t q s v (Pold := Pold) (fun τ : Fin 2 → PerceptronSpin N =>
      (((∑ i, (((τ 0).1 i : ℤˣ) : ℤ) * (((τ 1).1 i : ℤˣ) : ℤ) : ℝ) +
        (((τ 0).2 : ℤ) : ℝ) * (((τ 1).2 : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) ^ 2)
      (fun σ => sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hE2 (integral_nonneg fun _ => integral_nonneg fun _ =>
      sq_nonneg _))
  have hX₃ := fun s => (integral_integral_pi_tilted_cavity_pairFieldEnergy_le_exp_mul (R := ι) hu
    (1 / ((N : ℝ) + 1)) J t q s v (Pold := Pold) (fun σ => |g σ|) (fun σ => abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hE1 (integral_nonneg fun _ => integral_nonneg fun _ =>
      abs_nonneg _))
  have hcs := integral_integral_pi_smartPathFieldEnergy_abs_le_sqrt (R := ι) hV.measurable
    hV.le t (smartPathDisorder Pold v) g
  have hX₃' := fun s => (hX₃ s).trans (mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le)
  have hbd : ∀ s ∈ Set.Icc 0 (Real.pi / 2), |deriv ψ s| ≤
      (12 * (Fintype.card ι : ℝ) ^ 2 * Real.exp (6 * (Fintype.card ι : ℝ) + 12) *
          ((M : ℝ) / ((N : ℝ) + 1) * D) ^ 2 * √(∫ ω, ∫ σ : ι → SmartPathState N M,
            g (fun r => (σ r).1) ^ 2 ∂(Measure.pi fun _ : ι => (smartPathBase N M).tilted
              (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω))
            ∂smartPathDisorder Pold v) *
          √(∫ ω, ∫ τ : Fin 2 → SmartPathState N M,
            ((∑ i, (((τ 0).1.1 i : ℤ) : ℝ) * (((τ 1).1.1 i : ℤ) : ℝ) +
              (((τ 0).1.2 : ℤ) : ℝ) * (((τ 1).1.2 : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) ^ 2
            ∂(Measure.pi fun _ : Fin 2 => (smartPathBase N M).tilted
              (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω))
            ∂smartPathDisorder Pold v) +
        12 * (Fintype.card ι : ℝ) ^ 2 * Real.exp (12 * (Fintype.card ι : ℝ)) *
          (1 / ((N : ℝ) + 1)) * √(∫ ω, ∫ σ : ι → SmartPathState N M,
            g (fun r => (σ r).1) ^ 2 ∂(Measure.pi fun _ : ι => (smartPathBase N M).tilted
              (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω))
            ∂smartPathDisorder Pold v)) * (Real.sin s * Real.cos s) := by
    intro s hs
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hs.1
      (hs.2.trans (by linarith [Real.pi_pos]))
    have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
    have hsc : 0 ≤ Real.sin s * Real.cos s := mul_nonneg hsin hcos
    have h := (hb s).trans (abs_deriv_arith_cavity_spin (n := Fintype.card ι) (cJ := #J)
      (a := (M : ℝ) / ((N : ℝ) + 1) * D) (ε := 1 / ((N : ℝ) + 1)) (sc := |Real.sin s *
        Real.cos s|) hcJ0 hcJ ha0 hMD hc0.le (abs_nonneg _) (hX₁ s) (hX₂ s) (hX₃' s))
    rw [abs_of_nonneg hsc] at h
    linarith
  have key := Real.abs_sub_le_half_of_abs_deriv_le hder hbd
  simp only [hψ] at key
  refine key.trans ?_
  exact cavity_spin_final (Fintype.card ι) (m := (N : ℝ) + 1) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

end SpinGlasses
