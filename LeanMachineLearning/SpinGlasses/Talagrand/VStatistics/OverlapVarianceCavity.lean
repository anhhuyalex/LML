/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosPeriodic
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtAddSq
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFirstMoment
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityBgNotation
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
* `SpinGlasses.exists_abs_sub_cavityBg_spin_le`: the same with a background angle `φ` and a spin law
  `ρ` (Proposition 5.5.1 setting): the increment from `ψ = φ` to `ψ = π/2` is at most
  `Lⁿ ν(g²)^{1/2} ν((R₁₂ - q)²)^{1/2} + K/(N+1) ν(g²)^{1/2}`; it replaces the old statement in the
  chain and does not use `exists_abs_sub_cavity_spin_le`;
  `SpinGlasses.abs_sub_cavityBg_replicaFieldObservable_le` is its version for a general field
  observable (reused for (5.37)), `abs_sub_le_pi_mul_of_cavityBg_bounds` the angle integration;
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
  have hV := hu.toField (M := M) (1 / ((N : ℝ) + 1))
  have ha : |1 / ((N : ℝ) + 1)| * M * D = (M : ℝ) / ((N : ℝ) + 1) * D := by
    rw [abs_of_pos hc0]; ring
  have ha0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) * D := by positivity
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun s => ∫ p, ∫ σ, g (fun r => (σ r).1.1)
      ∂(Measure.pi fun _ : ι => ((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) J t q s p.1 p.2))
      ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    ⟨_, rfl⟩
  have hder : ∀ s, HasDerivAt ψ (deriv ψ s) s := fun s => by
    rw [hψ]
    exact (hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_eq hV J ht hq v hPold hint
      g s).differentiableAt.hasDerivAt
  have hb := fun s => abs_deriv_integral_integral_pi_tilted_cavityFieldEnergy_le hV J ht hq v
    hPold hint g Real.HolderConjugate.two_two s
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


section CavityBgIncrement

variable {N M : ℕ}

/-- The field vector of the interpolating cavity is `2π`-periodic in the angle `ψ`. -/
theorem cavityFieldVecBg_add_two_pi (J : Finset (Fin M)) (t q φ ψ : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldVecBg J t q φ (ψ + 2 * Real.pi) ω z x = cavityFieldVecBg J t q φ ψ ω z x := by
  funext k
  simp only [cavityFieldVecBg_def]
  by_cases hk : k ∈ J <;> simp [hk]

/-- The energy of the interpolating cavity is `2π`-periodic in the angle `ψ`. -/
theorem cavityFieldEnergyBg_add_two_pi (V : (Fin M → ℝ) → ℝ) (J : Finset (Fin M))
    (t q φ ψ : ℝ) (ω : SmartPathDisorder N M) (z : Fin M → ℝ) :
    cavityFieldEnergyBg V J t q φ (ψ + 2 * Real.pi) ω z = cavityFieldEnergyBg V J t q φ ψ ω z := by
  funext x
  rw [cavityFieldEnergyBg_def, cavityFieldEnergyBg_def, cavityFieldVecBg_add_two_pi]

/-- **First moment from second moment for the interpolating cavity average.** For a spin
observable `f` and the extended Gibbs law of the cavity with a background angle and a spin law,
`ν_{t,ψ}(|f|) ≤ ν_{t,ψ}(f²)^{1/2}`. -/
theorem integral_integral_pi_tilted_cavityFieldEnergyBg_abs_le_sqrt {R : Type*} [Fintype R]
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {V : (Fin M → ℝ) → ℝ}
    (hVm : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B) (J : Finset (Fin M)) (t q φ ψ : ℝ)
    {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))} [IsProbabilityMeasure P]
    (f : (R → PerceptronSpin N) → ℝ) :
    𝔼νBg⟨|f (fun r => (σ r).1.1)|⟩[p, σ; ρ, R, V, J, t, q, φ, ψ, P] ≤
      √(𝔼νBg⟨f (fun r => (σ r).1.1) ^ 2⟩[p, σ; ρ, R, V, J, t, q, φ, ψ, P]) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite f
  have hspin : Measurable fun b : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (R → SmartPathState N M × (Fin M → ℝ)) => fun r : R => (b.2 r).1.1 :=
    measurable_pi_iff.2 fun r => by fun_prop
  exact MeasureTheory.integral_integral_pi_tilted_abs_le_sqrt
    (Ω := SmartPathDisorder N M × (Fin M → ℝ))
    (α := SmartPathState N M × (Fin M → ℝ)) (ι := R)
    (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) (P := P)
    (E := fun p x => cavityFieldEnergyBg V J t q φ ψ p.1 p.2 x)
    (measurable_cavityFieldEnergyBg (N := N) hVm J t q φ ψ)
    (fun p => isProbabilityMeasure_tilted_cavityFieldEnergyBg hVm hB J t q φ ψ p)
    (G := fun p σ => f (fun r => (σ r).1.1)) ((measurable_of_finite f).comp hspin) (C := C)
    (fun _ σ => hC _)

/-- **Lemma 5.3.3 for the two-body energy, compared with the spin marginal.** For a nonnegative
spin observable `f`, the average of `f` under the interpolating cavity at any angle `ψ` is at most
`exp (2 n (2 |c| |J| M D))` times its average under the spin marginal `bgEff` of the cavity at the
angle `φ` (the interpolating system). -/
theorem integral_integral_pi_tilted_cavityFieldEnergyBg_pairFieldEnergy_le_exp_mul {R : Type*}
    [Fintype R] {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D) (c : ℝ)
    (J : Finset (Fin M)) (t q φ ψ : ℝ) {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ]
    [NeZero ρ] {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))} [IsProbabilityMeasure P]
    (f : (R → PerceptronSpin N) → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) :
    𝔼νBg⟨f (fun r => (σ r).1.1)⟩[p, σ; ρ, R, pairFieldEnergy c u, J, t, q, φ, ψ, P] ≤
      Real.exp (2 * Fintype.card R * (2 * |c| * J.card * M * D)) *
        𝔼ρ⟨f (fun r => (σ r).1)⟩[p, σ; ρ, R,
          fun z => bgEff[M, pairFieldEnergy c u, q, φ, z], t, P] := by
  obtain ⟨K, hK⟩ := exists_abs_le_of_finite f
  have hG : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (R → SmartPathState N M × (Fin M → ℝ)) => f (fun r => (p.2 r).1.1) :=
    (measurable_of_finite f).comp (by fun_prop)
  have h := integral_integral_pi_tilted_cavityFieldEnergyBg_le_exp_mul (R := R) (ρ := ρ)
    (hu.toField c).measurable (hu.toField (M := M) c).measurable
    (fun S => (hu.toField (M := M) c).le S)
    (fun S S' hSS' => abs_pairFieldEnergy_sub_le hu.abs_le J hSS') t q φ φ ψ (P := P)
    (G := fun _ σ => f fun r => (σ r).1.1) hG
    (fun _ σ => hf0 _) (fun _ σ => (le_abs_self _).trans (hK _))
  rw [← integral_integral_pi_tilted_cavityFieldEnergyBg_self_marginal_spin
    (hu.toField (M := M) c).measurable (fun S => (hu.toField (M := M) c).le S) J t q φ P f]
  exact h


/-- `n (2 n + 1) ≤ 4 ^ n`: the polynomial factor `2 n (2 n + 1)` of (5.35) and (5.37) is absorbed
in the `n`-th power `Lⁿ`. -/
theorem nat_mul_two_mul_add_one_le_four_pow (n : ℕ) : n * (2 * n + 1) ≤ 4 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · norm_num
    · rw [pow_succ]
      nlinarith [ih, hk]

/-- `K n (2 n + 1) e^{6 n} ≤ (4 K e⁶)ⁿ` for `K ≥ 1`: a constant factor and the polynomial factor of
(5.35), (5.37) are absorbed in the `n`-th power `Lⁿ` (both sides vanish or are `≥ 1` at `n = 0`). -/
theorem mul_natCast_mul_two_mul_add_one_mul_exp_le_pow {K : ℝ} (hK : 1 ≤ K) (n : ℕ) :
    K * ((n : ℝ) * (2 * n + 1)) * Real.exp (6 * n) ≤ (4 * K * Real.exp 6) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have h3 : (n : ℝ) * (2 * n + 1) ≤ 4 ^ n := by
      exact_mod_cast nat_mul_two_mul_add_one_le_four_pow n
    have h2 : K ≤ K ^ n := le_self_pow₀ hK hn.ne'
    have h4 : Real.exp (6 * n) = Real.exp 6 ^ n := by
      rw [mul_comm, Real.exp_nat_mul]
    rw [h4, mul_pow, mul_pow]
    calc K * ((n : ℝ) * (2 * n + 1)) * Real.exp 6 ^ n
        ≤ K ^ n * 4 ^ n * Real.exp 6 ^ n := by gcongr
      _ = _ := by ring


/-- **The angle-integration step of (5.35) and (5.37).** Let `Φ` be differentiable and
`2π`-periodic with `|Φ'(ψ)| ≤ 2n(2n+1) F |sin ψ cos ψ| (ν_ψ(f²)^{1/2} ν_ψ(g²)^{1/2} + c ν_ψ(|f|))`,
where the second moments `ν_ψ(f²)`, `ν_ψ(g²)` are comparable to the constants `A₁`, `A₂` up to
`e^{12 n}`, `e^{24}` (Lemma 5.3.3) and `ν_ψ(|f|) ≤ ν_ψ(f²)^{1/2}`.  Then the increment of `Φ` from
any angle `a` to `π / 2` is at most `π` times the bound at the constant angle-free level. -/
theorem abs_sub_le_pi_mul_of_cavityBg_bounds {Φ X₁ X₂ X₃ : ℝ → ℝ} {n c F A₁ A₂ : ℝ}
    (hn : 0 ≤ n) (hc : 0 ≤ c) (hF : 0 ≤ F)
    (hder : ∀ ψ, HasDerivAt Φ (deriv Φ ψ) ψ) (hper : ∀ ψ, Φ (ψ + 2 * Real.pi) = Φ ψ)
    (hb : ∀ ψ, |deriv Φ ψ| ≤ 2 * n * (2 * n + 1) * (F * |Real.sin ψ * Real.cos ψ|) *
      (√(X₁ ψ) * √(X₂ ψ) + c * X₃ ψ))
    (hX₁b : ∀ ψ, X₁ ψ ≤ Real.exp (12 * n) * A₁) (hX₂b : ∀ ψ, X₂ ψ ≤ Real.exp 24 * A₂)
    (hX₃0 : ∀ ψ, 0 ≤ X₃ ψ) (hX₃b : ∀ ψ, X₃ ψ ≤ √(X₁ ψ)) (a : ℝ) :
    |Φ (Real.pi / 2) - Φ a| ≤ Real.pi * (2 * n * (2 * n + 1) * F *
      (Real.exp (6 * n) * √A₁ * (Real.exp 12 * √A₂) + c * (Real.exp (6 * n) * √A₁))) := by
  have e1 : √(Real.exp (12 * n)) = Real.exp (6 * n) := by
    rw [← Real.exp_half]; congr 1; ring
  have e2 : √(Real.exp 24) = Real.exp 12 := by
    rw [← Real.exp_half]; congr 1; ring
  have hs1 : ∀ ψ, √(X₁ ψ) ≤ Real.exp (6 * n) * √A₁ := fun ψ => by
    refine (Real.sqrt_le_sqrt (hX₁b ψ)).trans_eq ?_
    rw [Real.sqrt_mul (Real.exp_pos _).le, e1]
  have hs2 : ∀ ψ, √(X₂ ψ) ≤ Real.exp 12 * √A₂ := fun ψ => by
    refine (Real.sqrt_le_sqrt (hX₂b ψ)).trans_eq ?_
    rw [Real.sqrt_mul (Real.exp_pos _).le, e2]
  have hbr : ∀ ψ, √(X₁ ψ) * √(X₂ ψ) + c * X₃ ψ ≤
      Real.exp (6 * n) * √A₁ * (Real.exp 12 * √A₂) + c * (Real.exp (6 * n) * √A₁) := fun ψ =>
    add_le_add (mul_le_mul (hs1 ψ) (hs2 ψ) (Real.sqrt_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left ((hX₃b ψ).trans (hs1 ψ)) hc)
  have hbr0 : ∀ ψ, 0 ≤ √(X₁ ψ) * √(X₂ ψ) + c * X₃ ψ := fun ψ => by
    have := hX₃0 ψ
    positivity
  have hbd : ∀ ψ, |deriv Φ ψ| ≤ (2 * n * (2 * n + 1) * F *
      (Real.exp (6 * n) * √A₁ * (Real.exp 12 * √A₂) + c * (Real.exp (6 * n) * √A₁))) *
        |Real.sin ψ * Real.cos ψ| := fun ψ => by
    refine (hb ψ).trans ?_
    have := mul_le_mul_of_nonneg_left (hbr ψ) (show 0 ≤ 2 * n * (2 * n + 1) *
      (F * |Real.sin ψ * Real.cos ψ|) by positivity)
    exact this.trans_eq (by ring)
  exact Real.abs_sub_le_pi_mul_of_abs_deriv_le_mul_abs_sin_mul_cos hder hper (by positivity) hbd a

/-- **The cavity increment of (5.35) and (5.37), with a background angle, for a general
observable.** Let `Φ(σ⃗, S̃⃗)` be a field observable (`ReplicaFieldObservable`) dominated, together
with its field partials in the rows `k ∈ J`, by `A |g(σ⃗)|` for a spin observable `g`.  For at most
three removed constraints `J`, any finite nonzero spin law `ρ` and any background angle `φ`, the
quenched cavity averages of `Φ` at the angles `ψ = π / 2` and `ψ = φ` on `J` differ by at most
`π · 2n(2n+1) · 12 A (e^{6n} ν(g²)^{1/2} e^{12} ν((R₁₂ - q)²)^{1/2} + e^{6n} ν(g²)^{1/2}/(N+1))`,
where `ν` is the spin marginal of the interpolating system.  Proof: the derivative bound
`abs_deriv_integral_integral_pi_tilted_cavityFieldEnergyBg_field_le` (`p₁ = p₂ = 2`), Lemma 5.3.3
(Bg) for the comparison of `ν_{t,ψ}` with `ν` and
`abs_sub_le_pi_mul_of_cavityBg_bounds` for the angle integration (the angle `φ` is arbitrary). -/
theorem abs_sub_cavityBg_replicaFieldObservable_le {ι : Type*} [Fintype ι]
    {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D) {N M : ℕ} {J : Finset (Fin M)}
    (hJ : J.card ≤ 3) {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold]
    (hstd : ∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)))
    (hint : ∀ k ∈ J, ∀ i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) (v : ℝ≥0)
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {t q φ : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hMD : (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1) (g : (ι → PerceptronSpin N) → ℝ)
    {Φ : (ι → PerceptronSpin N) → (ι → Fin M → ℝ) → ℝ}
    {Φ' : Fin M → ι → (ι → PerceptronSpin N) → (ι → Fin M → ℝ) → ℝ}
    {Φ'' : Fin M → ι → ι → (ι → PerceptronSpin N) → (ι → Fin M → ℝ) → ℝ} {C C' C'' : ℝ}
    (hΦ : ReplicaFieldObservable Φ Φ' Φ'' C C' C'') {A : ℝ} (hA : 0 ≤ A)
    (hΦf : ∀ x Y, |Φ x Y| ≤ A * |g x|) (hΦ'f : ∀ k ∈ J, ∀ r x Y, |Φ' k r x Y| ≤ A * |g x|)
    (hΦ''f : ∀ k ∈ J, ∀ r r' x Y, |Φ'' k r r' x Y| ≤ A * |g x|) :
    |∫ p, ∫ σ, Φ (fun r => (σ r).1.1)
          (fun r => cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ r)) ∂(Measure.pi fun _ : ι =>
        ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) J t q φ (Real.pi / 2)
            p.1 p.2))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) -
      ∫ p, ∫ σ, Φ (fun r => (σ r).1.1)
          (fun r => cavityFieldVecBg J t q φ φ p.1 p.2 (σ r)) ∂(Measure.pi fun _ : ι =>
        ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) J t q φ φ p.1 p.2))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))| ≤
      Real.pi * (2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 1) * (12 * A) *
        (Real.exp (6 * Fintype.card ι) *
            √(𝔼ρ⟨g (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) *
          (Real.exp 12 * √(𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)])) +
        1 / ((N : ℝ) + 1) * (Real.exp (6 * Fintype.card ι) *
            √(𝔼ρ⟨g (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]))))
      := by
  classical
  have hD : 0 ≤ D := hu.D_nonneg
  have hc0 : 0 < 1 / ((N : ℝ) + 1) := by positivity
  have hV := hu.toField (M := M) (1 / ((N : ℝ) + 1))
  have ha : |1 / ((N : ℝ) + 1)| * M * D = (M : ℝ) / ((N : ℝ) + 1) * D := by
    rw [abs_of_pos hc0]; ring
  have ha0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) * D := by positivity
  obtain ⟨Cg, hCg⟩ := exists_abs_le_of_finite g
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℝ, Ψ = fun ψ => ∫ p, ∫ σ : ι → SmartPathState N M × (Fin M → ℝ),
      Φ (fun r => (σ r).1.1) (fun r => cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r))
        ∂(Measure.pi fun _ : ι => ((smartBase[ρ, M]).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) J t q φ ψ p.1 p.2))
      ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    ⟨_, rfl⟩
  have hder : ∀ ψ, HasDerivAt Ψ (deriv Ψ ψ) ψ := fun ψ => by
    rw [hΨ]
    exact (hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergyBg_field_eq (R := ι) (ρ := ρ)
      hV J ht hq φ v hstd hint hΦ ψ).differentiableAt.hasDerivAt
  have hper : ∀ ψ, Ψ (ψ + 2 * Real.pi) = Ψ ψ := fun ψ => by
    simp only [hΨ, cavityFieldVecBg_add_two_pi, cavityFieldEnergyBg_add_two_pi]
  have hb := fun ψ => abs_deriv_integral_integral_pi_tilted_cavityFieldEnergyBg_field_le
    (R := ι) (ρ := ρ) hV J ht hq φ v hstd hint (f := fun x _ => g x)
    ((measurable_of_finite g).comp measurable_fst) (C₀ := Cg) (fun x _ => hCg x) hΦ hA hΦf hΦ'f
    hΦ''f Real.HolderConjugate.two_two ψ
  rw [← hΨ] at hb
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hb
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℝ → ℝ, X₁ = fun ψ => ∫ p, ∫ σ : ι → SmartPathState N M × (Fin M → ℝ),
      g (fun r => (σ r).1.1) ^ 2 ∂(Measure.pi fun _ : ι => ((smartBase[ρ, M]).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) J t q φ ψ p.1 p.2))
      ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℝ → ℝ, X₂ = fun ψ => ∫ p, ∫ τ : Fin 2 → SmartPathState N M ×
      (Fin M → ℝ), (((∑ i, (((τ 0).1.1.1 i : ℤ) : ℝ) * (((τ 1).1.1.1 i : ℤ) : ℝ)) +
        (((τ 0).1.1.2 : ℤ) : ℝ) * (((τ 1).1.1.2 : ℤ) : ℝ)) / (N + 1) - q) ^ 2
      ∂(Measure.pi fun _ : Fin 2 => ((smartBase[ρ, M]).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) J t q φ ψ p.1 p.2))
      ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    ⟨_, rfl⟩
  obtain ⟨X₃, hX₃⟩ : ∃ X₃ : ℝ → ℝ, X₃ = fun ψ => ∫ p, ∫ σ : ι → SmartPathState N M × (Fin M → ℝ),
      |g (fun r => (σ r).1.1)| ∂(Measure.pi fun _ : ι => ((smartBase[ρ, M]).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) J t q φ ψ p.1 p.2))
      ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    ⟨_, rfl⟩
  have hb' : ∀ ψ, |deriv Ψ ψ| ≤ 2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 1) *
      (#J * (A * (1 + |1 / ((N : ℝ) + 1)| * M * D) ^ 2 * |Real.sin ψ * Real.cos ψ|)) *
      (√(X₁ ψ) * √(X₂ ψ) + 1 / ((N : ℝ) + 1) * X₃ ψ) := fun ψ => by
    rw [hX₁, hX₂, hX₃]
    exact hb ψ
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = 𝔼ρ⟨g (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
      fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
      (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = 𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
      fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
      (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := ⟨_, rfl⟩
  rw [← hA₁, ← hA₂]
  have hA₁0 : 0 ≤ A₁ := by
    rw [hA₁]; exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hA₂0 : 0 ≤ A₂ := by
    rw [hA₂]; exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hcJ0 : (0 : ℝ) ≤ #J := Nat.cast_nonneg _
  have hcJ : (#J : ℝ) ≤ 3 := by exact_mod_cast hJ
  have hn0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hJa : (#J : ℝ) * (|1 / ((N : ℝ) + 1)| * M * D) ≤ 3 := by
    rw [ha]
    calc (#J : ℝ) * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 3 * 1 := mul_le_mul hcJ hMD ha0 (by norm_num)
      _ = 3 := by norm_num
  have hE1 : Real.exp (2 * (Fintype.card ι : ℝ) * (2 * |1 / ((N : ℝ) + 1)| * #J * M * D)) ≤
      Real.exp (12 * (Fintype.card ι : ℝ)) := by
    refine Real.exp_le_exp.2 ?_
    have : 2 * (Fintype.card ι : ℝ) * (2 * |1 / ((N : ℝ) + 1)| * #J * M * D) =
        4 * Fintype.card ι * ((#J : ℝ) * (|1 / ((N : ℝ) + 1)| * M * D)) := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hJa (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hn0)]
  have hE2 : Real.exp (2 * (Fintype.card (Fin 2) : ℝ) *
      (2 * |1 / ((N : ℝ) + 1)| * #J * M * D)) ≤ Real.exp 24 := by
    refine Real.exp_le_exp.2 ?_
    have : 2 * (Fintype.card (Fin 2) : ℝ) * (2 * |1 / ((N : ℝ) + 1)| * #J * M * D) =
        8 * ((#J : ℝ) * (|1 / ((N : ℝ) + 1)| * M * D)) := by
      rw [Fintype.card_fin]; push_cast; ring
    rw [this]
    linarith
  have hX₁b : ∀ ψ, X₁ ψ ≤ Real.exp (12 * Fintype.card ι) * A₁ := fun ψ => by
    have h := integral_integral_pi_tilted_cavityFieldEnergyBg_pairFieldEnergy_le_exp_mul
      (R := ι) (ρ := ρ) hu (1 / ((N : ℝ) + 1)) J t q φ ψ
      (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
      (fun σ => g σ ^ 2) (fun σ => sq_nonneg _)
    rw [hX₁, hA₁]
    exact h.trans (mul_le_mul_of_nonneg_right hE1 (by rw [← hA₁]; exact hA₁0))
  have hX₂b : ∀ ψ, X₂ ψ ≤ Real.exp 24 * A₂ := fun ψ => by
    have h := integral_integral_pi_tilted_cavityFieldEnergyBg_pairFieldEnergy_le_exp_mul
      (R := Fin 2) (ρ := ρ) hu (1 / ((N : ℝ) + 1)) J t q φ ψ
      (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
      (fun τ : Fin 2 → PerceptronSpin N => Rov[N, τ, q] ^ 2) (fun σ => sq_nonneg _)
    rw [hX₂, hA₂]
    exact h.trans (mul_le_mul_of_nonneg_right hE2 (by rw [← hA₂]; exact hA₂0))
  have hX₃b : ∀ ψ, X₃ ψ ≤ √(X₁ ψ) := fun ψ => by
    rw [hX₁, hX₃]
    exact integral_integral_pi_tilted_cavityFieldEnergyBg_abs_le_sqrt hV.measurable hV.le J t q φ ψ
      (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) g
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card ι := ⟨_, rfl⟩
  rw [← hn] at hb' hX₁b
  have hn0' : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  have hX₃0 : ∀ ψ, 0 ≤ X₃ ψ := fun ψ => by
    rw [hX₃]; exact integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _
  have hx1 : |1 / ((N : ℝ) + 1)| * M * D ≤ 1 := by rw [ha]; exact hMD
  have hx0 : 0 ≤ |1 / ((N : ℝ) + 1)| * M * D := by positivity
  have hfac : (#J : ℝ) * (A * (1 + |1 / ((N : ℝ) + 1)| * M * D) ^ 2) ≤ 12 * A := by
    have h4 : (1 + |1 / ((N : ℝ) + 1)| * M * D) ^ 2 ≤ 4 := by nlinarith
    calc (#J : ℝ) * (A * (1 + |1 / ((N : ℝ) + 1)| * M * D) ^ 2) ≤ 3 * (A * 4) :=
        mul_le_mul hcJ (mul_le_mul_of_nonneg_left h4 hA) (by positivity) (by norm_num)
      _ = 12 * A := by ring
  have hb'' : ∀ ψ, |deriv Ψ ψ| ≤ 2 * n * (2 * n + 1) * ((12 * A) * |Real.sin ψ * Real.cos ψ|) *
      (√(X₁ ψ) * √(X₂ ψ) + 1 / ((N : ℝ) + 1) * X₃ ψ) := fun ψ => by
    refine (hb' ψ).trans ?_
    have hbr0 : 0 ≤ √(X₁ ψ) * √(X₂ ψ) + 1 / ((N : ℝ) + 1) * X₃ ψ := by
      have := hX₃0 ψ
      positivity
    refine mul_le_mul_of_nonneg_right ?_ hbr0
    have : #J * (A * (1 + |1 / ((N : ℝ) + 1)| * M * D) ^ 2 * |Real.sin ψ * Real.cos ψ|) =
        (#J * (A * (1 + |1 / ((N : ℝ) + 1)| * M * D) ^ 2)) * |Real.sin ψ * Real.cos ψ| := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac (abs_nonneg _))
      (by positivity)
  have hmain := abs_sub_le_pi_mul_of_cavityBg_bounds hn0' hc0.le (by positivity) hder
    hper hb'' hX₁b hX₂b hX₃0 hX₃b φ
  simp only [hΨ] at hmain
  rw [hn] at hmain
  exact hmain

/-- **Lemma 5.3.2, (5.35), with a background angle and a spin law, for a spin observable `g`.**
Let `J` be at most three removed constraints, `ρ` any finite nonzero spin law and `φ` any real
background angle of the fields off `J`.  The cavity average of `g` at the angle `ψ = π / 2` on `J`
differs from its value at `ψ = φ` (the interpolating system itself) by at most
`Lⁿ ν(g²)^{1/2} ν((R₁₂ - q)²)^{1/2} + K/(N+1) ν(g²)^{1/2}`, where `ν` is the spin marginal of the
interpolating system (the smart-path Gibbs law of `bgEff`).  Proof:
`abs_sub_cavityBg_replicaFieldObservable_le` for the spin observable `g`
(`replicaFieldObservable_of_spin`, `A = 1`), with the constants absorbed into `Lⁿ` and `K`.
The factor
`(M/(N+1) D)²` of the spin-only statement `exists_abs_sub_cavity_spin_le` is replaced by the
constant `(1 + M D/(N+1))² ≤ 4` of the field version. -/
theorem exists_abs_sub_cavityBg_spin_le :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D → ∀ n : ℕ,
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ {N M : ℕ} {J : Finset (Fin M)}, J.card ≤ 3 →
      ∀ {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold],
      (∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ))) →
      (∀ k ∈ J, ∀ i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0)
      {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {t q φ : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 →
      ∀ g : (ι → PerceptronSpin N) → ℝ,
      |𝔼νBg⟨g (fun r => (σ r).1.1)⟩[p, σ; ρ, ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q, φ,
            Real.pi / 2,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
        𝔼νBg⟨g (fun r => (σ r).1.1)⟩[p, σ; ρ, ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q, φ,
            φ, (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]| ≤
        L ^ n *
          √(𝔼ρ⟨g (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) *
          √(𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) +
        Kc / ((N : ℝ) + 1) *
          √(𝔼ρ⟨g (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) := by
  classical
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = max 1 (24 * Real.pi * Real.exp 12) := ⟨_, rfl⟩
  have hK₀1 : 1 ≤ K₀ := by rw [hK₀]; exact le_max_left _ _
  have hK₀2 : 24 * Real.pi * Real.exp 12 ≤ K₀ := by rw [hK₀]; exact le_max_right _ _
  refine ⟨4 * K₀ * Real.exp 6, by positivity, fun {u w w₁ D} hu n =>
    ⟨24 * Real.pi * ((n : ℝ) * (2 * n + 1)) * Real.exp (6 * n), by positivity, ?_⟩⟩
  intro ι _ hn N M J hJ Pold _ hstd hint v ρ _ _ t q φ ht hq hMD g
  subst hn
  obtain ⟨Cg, hCg⟩ := exists_abs_le_of_finite g
  have hobs := replicaFieldObservable_of_spin (X := ι → PerceptronSpin N) (R := ι)
    (ι := Fin M) (measurable_of_finite g) hCg
  have h := abs_sub_cavityBg_replicaFieldObservable_le hu hJ hstd hint v (ρ := ρ) (t := t) (q := q)
    (φ := φ) ht hq hMD g (Φ := fun x _ => g x) hobs (A := 1) zero_le_one (fun x Y => by simp)
    (fun k _ r x Y => by simp)
    (fun k _ r r' x Y => by simp)
  refine h.trans ?_
  have habs := mul_natCast_mul_two_mul_add_one_mul_exp_le_pow hK₀1 (Fintype.card ι)
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = 𝔼ρ⟨g (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
      fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
      (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = 𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
      fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
      (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := ⟨_, rfl⟩
  rw [← hA₁, ← hA₂]
  have hs0 : 0 ≤ √A₁ * √A₂ := by positivity
  calc Real.pi * (2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 1) * (12 * 1) *
        (Real.exp (6 * Fintype.card ι) * √A₁ * (Real.exp 12 * √A₂) +
          1 / ((N : ℝ) + 1) * (Real.exp (6 * Fintype.card ι) * √A₁)))
      = (24 * Real.pi * Real.exp 12 * ((Fintype.card ι : ℝ) * (2 * Fintype.card ι + 1)) *
          Real.exp (6 * Fintype.card ι)) * (√A₁ * √A₂) +
        24 * Real.pi * ((Fintype.card ι : ℝ) * (2 * Fintype.card ι + 1)) *
          Real.exp (6 * Fintype.card ι) / ((N : ℝ) + 1) * √A₁ := by ring
    _ ≤ (4 * K₀ * Real.exp 6) ^ Fintype.card ι * (√A₁ * √A₂) +
        24 * Real.pi * ((Fintype.card ι : ℝ) * (2 * Fintype.card ι + 1)) *
          Real.exp (6 * Fintype.card ι) / ((N : ℝ) + 1) * √A₁ := by
        refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ hs0) _
        calc 24 * Real.pi * Real.exp 12 * ((Fintype.card ι : ℝ) * (2 * Fintype.card ι + 1)) *
              Real.exp (6 * Fintype.card ι)
            ≤ K₀ * ((Fintype.card ι : ℝ) * (2 * Fintype.card ι + 1)) *
              Real.exp (6 * Fintype.card ι) := by gcongr
          _ ≤ _ := habs
    _ = _ := by ring

end CavityBgIncrement

end SpinGlasses
