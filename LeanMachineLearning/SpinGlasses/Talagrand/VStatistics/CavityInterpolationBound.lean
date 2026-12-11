/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaSegment
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityInterpolationSpeed
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityInterpolationZero
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FunctionalEquation

/-!
# Proposition 5.5.1: the cavity interpolation bound

Talagrand, *Spin Glasses* Vol. I, Section 5.5, Proposition 5.5.1, (5.69)--(5.70), proof
(5.71)--(5.76) assembled.

* `SpinGlasses.exists_abs_integral_cavityBg_interp_sub_le`: (5.76) for a general observable
  `Φ(σ, Y)` of the spins and of the interpolated fields, dominated by a spin observable `|f|`, for
  the interpolating system with a background angle `φ` and a spin law `ρ`: the average at `s = 1`
  is within `Lⁿ α D E⟨f²⟩^{1/2} E⟨(R₁₂ - q)²⟩^{1/2} + K/√(N+1) E⟨f²⟩^{1/2}` of the average at
  `s = 0`; Theorem 5.4.3 for the extended deleted system
  (`exists_integral_integral_sq_empiricalFieldBg_le`) is its only input, no hypothesis;
* `SpinGlasses.exists_abs_integral_cavity_interp_sub_le`: the smart-path case `φ = 0`, `ρ` the
  counting measure;
* `SpinGlasses.exists_abs_sub_integral_cavity_le_of_card`: **Proposition 5.5.1, (5.69)** for any
  finite replica type `ι` of cardinality `n`;
* `SpinGlasses.exists_abs_sub_integral_cavity_pairTriple_le_of_card`: **Proposition 5.5.1,
  (5.70)**, same generality;
* `SpinGlasses.abs_le_of_segment_speed_bound`: the arithmetic of the constants (the factor
  `2 e^{2 n δ}`, the speed bound (5.75) and `√(a + b) ≤ √a + √b`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-- `2 n m ≤ (4 m)^n` for `m ≥ 1`: a factor `n` is absorbed in the `n`-th power (used to put the
factor `2 e^{2 n δ} n` of (5.76) into `Lⁿ`). -/
theorem two_mul_natCast_mul_le_pow_four {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (n : ℕ) {m : 𝕜} (hm : 1 ≤ m) : 2 * n * m ≤ (4 * m) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have h1 : (n : 𝕜) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : m ≤ m ^ n := le_self_pow₀ hm hn.ne'
    have h3 : (2 : 𝕜) * 2 ^ n ≤ 4 ^ n := by
      calc (2 : 𝕜) * 2 ^ n = 2 ^ (n + 1) := by ring
        _ ≤ 2 ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4 ^ n := by rw [pow_mul]; norm_num
    calc 2 * (n : 𝕜) * m ≤ 2 * 2 ^ n * m ^ n := by gcongr
      _ = (2 * 2 ^ n) * m ^ n := by ring
      _ ≤ 4 ^ n * m ^ n := by gcongr
      _ = (4 * m) ^ n := by rw [mul_pow]

/-- **The constants of (5.76).** Let `X` be the error, bounded by `2 e^{2 n δ} √F √S` (the segment
bound), with `δ ≤ 6`, and let the speed second moment satisfy the bound (5.75)
`S ≤ 2 (n j)² e^{2a} (L₁ a² Q + K₁ / m) + 2 (n (j² D / (2 m)))²` with `j ≤ 3`, `a = α D ≤ 1`,
`m = N + 1 ≥ 1`. Then `X ≤ Lⁿ a √F √Q + Kc / √m √F` with `L` depending only on `L₁` and `Kc` on
`n, K₁, D`: take square roots (`√(x + y) ≤ √x + √y`) and absorb `2 n e^{12 n}` in `Lⁿ` by
`two_mul_natCast_mul_le_pow_four`. -/
theorem abs_le_of_segment_speed_bound {L₁ K₁ D : ℝ} (hL₁ : 0 ≤ L₁) (hK₁ : 0 ≤ K₁)
    (n : ℕ) {j a δ Q S X F m : ℝ} (hj0 : 0 ≤ j) (hj : j ≤ 3) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hδ : δ ≤ 6) (hQ : 0 ≤ Q) (hm : 1 ≤ m)
    (hS : S ≤ 2 * (n * j) ^ 2 * Real.exp (2 * a) * (L₁ * a ^ 2 * Q + K₁ / m) +
      2 * (n * (1 / m / 2 * j ^ 2 * D)) ^ 2)
    (hX : X ≤ 2 * Real.exp (2 * n * δ) * √F * √S) :
    X ≤ (Real.exp 12 * (4 * max 1 (3 * Real.exp 1 * √(2 * L₁)))) ^ n * a * √F * √Q +
      (2 * Real.exp (12 * n) * n * √(18 * Real.exp 1 ^ 2 * K₁ + 41 * D ^ 2)) / √m * √F := by
  have hm0 : 0 < m := by linarith
  have hs : 1 ≤ √m := by simpa using Real.sqrt_le_sqrt hm
  have hs2 : √m ^ 2 = m := Real.sq_sqrt hm0.le
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = 3 * Real.exp 1 * √(2 * L₁) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2, A2 = √(18 * Real.exp 1 ^ 2 * K₁ + 41 * D ^ 2) := ⟨_, rfl⟩
  have hA1' : 0 ≤ A1 := by rw [hA1]; positivity
  have hA2' : 0 ≤ A2 := by rw [hA2]; positivity
  have hA1sq : A1 ^ 2 = 18 * Real.exp 1 ^ 2 * L₁ := by
    rw [hA1, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hA2sq : A2 ^ 2 = 18 * Real.exp 1 ^ 2 * K₁ + 41 * D ^ 2 := by
    rw [hA2, Real.sq_sqrt (by positivity)]
  have hea : Real.exp (2 * a) ≤ Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  have he0 : 0 < Real.exp (2 * a) := Real.exp_pos _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hj2 : j ^ 2 ≤ 9 := by nlinarith only [hj0, hj]
  have hj4 : j ^ 2 * j ^ 2 ≤ 81 := by nlinarith only [hj0, hj, hj2, sq_nonneg j]
  -- the square-root bound for the speed
  have hSb : S ≤ (A1 * n * a * √Q + A2 * n / √m) ^ 2 := by
    have hx : 0 ≤ A1 * n * a * √Q := by positivity
    have hy : 0 ≤ A2 * n / √m := by positivity
    have hxy : (A1 * n * a * √Q) ^ 2 + (A2 * n / √m) ^ 2 ≤
        (A1 * n * a * √Q + A2 * n / √m) ^ 2 := by
      have := mul_nonneg hx hy
      generalize A1 * n * a * √Q = x at *
      generalize A2 * n / √m = y at *
      nlinarith
    refine hS.trans (le_trans ?_ hxy)
    have hx2 : (A1 * n * a * √Q) ^ 2 = 18 * Real.exp 1 ^ 2 * L₁ * n ^ 2 * a ^ 2 * Q := by
      rw [mul_pow, mul_pow, mul_pow, hA1sq, Real.sq_sqrt hQ]
    have hy2 : (A2 * n / √m) ^ 2 =
        (18 * Real.exp 1 ^ 2 * K₁ + 41 * D ^ 2) * n ^ 2 / m := by
      rw [div_pow, mul_pow, hA2sq, hs2]
    rw [hx2, hy2]
    have h1 : 2 * (n * j) ^ 2 * Real.exp (2 * a) * (L₁ * a ^ 2 * Q) ≤
        18 * Real.exp 1 ^ 2 * L₁ * n ^ 2 * a ^ 2 * Q := by
      have : 2 * (n * j) ^ 2 * Real.exp (2 * a) ≤ 2 * (n ^ 2 * 9) * Real.exp 1 ^ 2 := by
        rw [mul_pow]; gcongr
      have h' : 0 ≤ L₁ * a ^ 2 * Q := by positivity
      calc 2 * (n * j) ^ 2 * Real.exp (2 * a) * (L₁ * a ^ 2 * Q)
          ≤ 2 * (n ^ 2 * 9) * Real.exp 1 ^ 2 * (L₁ * a ^ 2 * Q) := by gcongr
        _ = _ := by ring
    have h2 : 2 * (n * j) ^ 2 * Real.exp (2 * a) * (K₁ / m) ≤
        18 * Real.exp 1 ^ 2 * K₁ * n ^ 2 / m := by
      have : 2 * (n * j) ^ 2 * Real.exp (2 * a) ≤ 2 * (n ^ 2 * 9) * Real.exp 1 ^ 2 := by
        rw [mul_pow]; gcongr
      calc 2 * (n * j) ^ 2 * Real.exp (2 * a) * (K₁ / m)
          ≤ 2 * (n ^ 2 * 9) * Real.exp 1 ^ 2 * (K₁ / m) := by gcongr
        _ = _ := by ring
    have h3 : 2 * (n * (1 / m / 2 * j ^ 2 * D)) ^ 2 ≤ 41 * D ^ 2 * n ^ 2 / m := by
      have e : 2 * (n * (1 / m / 2 * j ^ 2 * D)) ^ 2 =
          n ^ 2 * D ^ 2 * (j ^ 2 * j ^ 2) / (2 * m ^ 2) := by
        field_simp
      rw [e, div_le_div_iff₀ (by positivity) hm0]
      have hnD : 0 ≤ n ^ 2 * D ^ 2 := by positivity
      have h81 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj4 hnD) hm0.le
      have hmm := mul_nonneg (mul_nonneg hnD hm0.le) (sub_nonneg.2 hm)
      have e1 : n ^ 2 * D ^ 2 * m * (m - 1) =
          n ^ 2 * D ^ 2 * m * m - n ^ 2 * D ^ 2 * m := by ring
      have e2 : 41 * D ^ 2 * n ^ 2 * (2 * m ^ 2) = 82 * (n ^ 2 * D ^ 2 * m * m) := by ring
      have hz2 := mul_nonneg hnD hm0.le
      have e4 : n ^ 2 * D ^ 2 * 81 * m = 81 * (n ^ 2 * D ^ 2 * m) := by ring
      rw [e2]
      rw [e1] at hmm
      rw [e4] at h81
      generalize n ^ 2 * D ^ 2 * m * m = z1 at hmm ⊢
      generalize n ^ 2 * D ^ 2 * m = z2 at hmm h81 hz2 ⊢
      generalize n ^ 2 * D ^ 2 * (j ^ 2 * j ^ 2) * m = z3 at h81 ⊢
      linarith only [hmm, h81, hz2]
    calc _ = 2 * (n * j) ^ 2 * Real.exp (2 * a) * (L₁ * a ^ 2 * Q) +
          (2 * (n * j) ^ 2 * Real.exp (2 * a) * (K₁ / m) +
            2 * (n * (1 / m / 2 * j ^ 2 * D)) ^ 2) := by ring
      _ ≤ _ := by
        gcongr
        refine add_le_add h2 h3 |>.trans (le_of_eq ?_)
        ring
  have hsq : √S ≤ A1 * n * a * √Q + A2 * n / √m := by
    calc √S ≤ √((A1 * n * a * √Q + A2 * n / √m) ^ 2) := Real.sqrt_le_sqrt hSb
      _ = _ := Real.sqrt_sq (by positivity)
  have hexp : Real.exp (2 * n * δ) ≤ Real.exp (12 * n) :=
    Real.exp_le_exp.2 (by have := mul_nonneg hn0 (sub_nonneg.2 hδ); linarith)
  have hL : 2 * Real.exp (12 * n) * n * A1 ≤ (Real.exp 12 * (4 * max 1 A1)) ^ n := by
    have := two_mul_natCast_mul_le_pow_four n (m := max 1 A1) (le_max_left _ _)
    calc 2 * Real.exp (12 * n) * n * A1 = Real.exp (12 * n) * (2 * n * A1) := by ring
      _ ≤ Real.exp (12 * n) * (2 * n * max 1 A1) := by
          gcongr
          exact le_max_right _ _
      _ ≤ Real.exp (12 * n) * (4 * max 1 A1) ^ n := by gcongr
      _ = _ := by
        rw [mul_pow (Real.exp 12), mul_comm (12 : ℝ) (n : ℝ), Real.exp_nat_mul]
  rw [← hA1, ← hA2]
  have hF : 0 ≤ √F := Real.sqrt_nonneg _
  calc X ≤ 2 * Real.exp (2 * n * δ) * √F * √S := hX
    _ ≤ 2 * Real.exp (12 * n) * √F * (A1 * n * a * √Q + A2 * n / √m) := by gcongr
    _ = (2 * Real.exp (12 * n) * n * A1) * a * √F * √Q +
        2 * Real.exp (12 * n) * n * A2 / √m * √F := by
        ring
    _ ≤ _ := by
        gcongr


/-- **(5.76) for a general observable, with a background angle `φ` and a spin law `ρ`.** The
cavity average at `ψ = π / 2` of the interpolating energy `interpFieldEnergy … 1` is within the
error of that of `interpFieldEnergy … 0`, where the deleted-system moments on the right are those
of the *interpolating* deleted system, `W z = bgEff[M, VK, q, φ, z]` (for `cos φ = √s`, the
`interpEff` of the book's interpolating system).  The constants are uniform in `φ` and `ρ`.

Theorem 5.4.3 for the extended deleted system (the speed bound (5.65) with the interpolating fields
`cos φ S + sin φ θ`) is `exists_integral_integral_sq_empiricalFieldBg_le`; there is no further
hypothesis.  Proof: as for
`exists_abs_integral_cavity_interp_sub_le`, with the endpoint computations
`integral_integral_pi_tilted_interp_zero_spinBg`,
`integral_integral_pi_tilted_interp_zero_speed_sq_leBg` after the gluing of two copies of
`(z, ξ̂)`. -/
theorem exists_abs_integral_cavityBg_interp_sub_le :
    ∃ c₀ L : ℝ, 1 ≤ c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      (∀ x y, u x y = u y x) → ∀ n : ℕ, ∃ Kc : ℝ, 0 ≤ Kc ∧
      ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ {N M : ℕ} {J K : Finset (Fin M)},
      K = Jᶜ → J.card ≤ 3 → ∀ {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold],
      (∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) → Pold.map (fun g l => g (π l)) = Pold) →
      (∀ k ∈ K, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ))) →
      (∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0) {α : ℝ},
      α = K.card / ((N : ℝ) + 1) → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      ∀ {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {t q φ : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      ∀ {Φ : (ι → PerceptronSpin N) → (ι → Fin M → ℝ) → ℝ}
        {f : (ι → PerceptronSpin N) → ℝ}, Measurable (uncurry Φ) →
      (∀ σ Y, |Φ σ Y| ≤ |f σ|) →
      |𝔼νBg⟨Φ (fun r => (σ r).1.1) (fun r => cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ r))⟩[
            p, σ; ρ, ι, interpFieldEnergy (1 / ((N : ℝ) + 1)) u γ J 1, J, t, q, φ, Real.pi / 2,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
        𝔼νBg⟨Φ (fun r => (σ r).1.1)
            (fun r => cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ r))⟩[
            p, σ; ρ, ι, interpFieldEnergy (1 / ((N : ℝ) + 1)) u γ J 0, J, t, q, φ, Real.pi / 2,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]| ≤
        L ^ n * (α * D) *
          √(𝔼ρ⟨f (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, VK[1 / ((N : ℝ) + 1), u, K], q, φ, z], t,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) *
          √(𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
              fun z => bgEff[M, VK[1 / ((N : ℝ) + 1), u, K], q, φ, z], t,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) +
        Kc / √((N : ℝ) + 1) *
          √(𝔼ρ⟨f (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, VK[1 / ((N : ℝ) + 1), u, K], q, φ, z], t,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) := by
  obtain ⟨c₁, L₁, hc₁, hL₁, h⟩ := exists_integral_integral_sq_empiricalFieldBg_le
  refine ⟨max c₁ 1, Real.exp 12 * (4 * max 1 (3 * Real.exp 1 * √(2 * L₁))),
    le_max_right _ _, by positivity, fun {u w w₁ D} hu hsymm n => ?_⟩
  obtain ⟨K₁, hK₁, hK⟩ := h hu hsymm
  refine ⟨2 * Real.exp (12 * n) * n * √(18 * Real.exp 1 ^ 2 * K₁ + 41 * D ^ 2), by positivity,
    fun {ι} _ hn {N M J K} hKJ hJ {Pold} _ hexch hstd hint v {α} hα hαD {ρ} _ _ {t q φ} ht hq
      {γ} hγm hγfix {Φ f} hΦ hΦf => ?_⟩
  subst hKJ hn
  have hD : 0 ≤ D := hu.D_nonneg
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hαM : α ≤ (M : ℝ) / ((N : ℝ) + 1) := by
    rw [hα]
    gcongr
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin M)
  have hP0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) * D := by positivity
  have hMD : (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 :=
    (le_mul_of_one_le_left hP0 (le_max_right _ _)).trans hαD
  have hαD1 : α * D ≤ 1 := (mul_le_mul_of_nonneg_right hαM hD).trans hMD
  have hc₁αD : c₁ * (α * D) ≤ 1 :=
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hαM hD) hc₁.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hP0)).trans hαD
  have hγb : ∀ y, |γ y| ≤ α * D := fun y => by
    rw [hγfix y]
    exact abs_tiltedFieldOperator_le hα0 hu.abs_le _ y
  have hα' : α = 1 / ((N : ℝ) + 1) * ((Jᶜ).card : ℝ) := by rw [hα]; ring
  have hc0 : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
  have hVm : Measurable (VK[1 / ((N : ℝ) + 1), u, Jᶜ] : (Fin M → ℝ) → ℝ) :=
    (Finset.measurable_sum _ fun k₁ _ => Finset.measurable_sum _ fun k₂ _ =>
      hu.measurable_uncurry.comp
        ((measurable_pi_apply k₁).prodMk (measurable_pi_apply k₂))).const_mul _
  have hVb : ∀ S : Fin M → ℝ, VK[1 / ((N : ℝ) + 1), u, Jᶜ] S ≤
      |1 / ((N : ℝ) + 1)| / 2 * (Jᶜ.card : ℝ) ^ 2 * D := fun S =>
    (le_abs_self _).trans (abs_pairFieldSum_le hu.abs_le Jᶜ S)
  -- the bound (5.65) of Theorem 5.4.3 for the extended deleted system
  have hSb := hK hexch hstd hint v hα hc₁αD (ρ := ρ) (φ := φ) ht hq hγm hγfix
  obtain ⟨g, hg, hgm, hg0, hgC⟩ := exists_sq_aempBg_observable (N := N) (M := M)
    (c := 1 / ((N : ℝ) + 1)) (K := Jᶜ) hu hc0 hα' hγm hγb t q φ
  have hSb' : ∀ y, ∫ p, ∫ x, (1 / ((N : ℝ) + 1) * ∑ k ∈ Jᶜ,
      u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 x k) y - γ y) ^ 2 ∂(((smartBase[ρ, M]).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg (VK[1 / ((N : ℝ) + 1), u, Jᶜ]) ∅ t q φ φ p.1 p.2))
      ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) ≤
      L₁ * (α * D) ^ 2 * 𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
          fun z => bgEff[M, VK[(1 / ((N : ℝ) + 1)), u, Jᶜ], q, φ, z], t,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] +
        K₁ / ((N : ℝ) + 1) := fun y => by
    refine le_trans (le_of_eq ?_) (hSb y)
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    have hprobp := isProbabilityMeasure_tilted_cavityFieldEnergyBg (ρ := ρ) hVm hVb ∅ t q φ φ p
    have hfm : Measurable fun x : SmartPathState N M × (Fin M → ℝ) => g p x y :=
      hgm.comp (f := fun x : SmartPathState N M × (Fin M → ℝ) => ((p, x), y)) (by fun_prop)
    simp only [hg] at hfm
    exact (integral_comp_eval (μ := fun _ : Fin 1 => ((smartBase[ρ, M]).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg (VK[1 / ((N : ℝ) + 1), u, Jᶜ]) ∅ t q φ φ p.1 p.2)) (i := 0)
      (f := fun x => (1 / ((N : ℝ) + 1) * ∑ k ∈ Jᶜ,
        u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 x k) y - γ y) ^ 2)
      hfm.aestronglyMeasurable).symm
  have hQ0 : 0 ≤ 𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
      fun z => bgEff[M, VK[(1 / ((N : ℝ) + 1)), u, Jᶜ], q, φ, z], t,
      (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] :=
    integral_nonneg fun p => integral_nonneg fun τ => sq_nonneg _
  obtain ⟨Bv, hBv⟩ : ∃ Bv : ℝ, Bv = |1 / ((N : ℝ) + 1)| / 2 * (M : ℝ) ^ 2 * D +
      (J.card : ℝ) * (α * D) := ⟨_, rfl⟩
  have hEb (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (Y : Fin M → ℝ) :
      |interpFieldEnergy (1 / ((N : ℝ) + 1)) u γ J s Y| ≤ Bv := by
    rw [hBv]; exact abs_interpFieldEnergy_le hu.abs_le hγb hs Y
  have hE0m := measurable_cavityFieldEnergyBg (N := N)
    (measurable_interpFieldEnergy (c := 1 / ((N : ℝ) + 1)) (J := J) hu.measurable_uncurry hγm 0)
    J t q φ (Real.pi / 2)
  have hE1m := measurable_cavityFieldEnergyBg (N := N)
    (measurable_interpFieldEnergy (c := 1 / ((N : ℝ) + 1)) (J := J) hu.measurable_uncurry hγm 1)
    J t q φ (Real.pi / 2)
  have hAint : Integrable (fun p : SmartPathDisorder N M × (Fin M → ℝ) =>
      Real.exp (2 * ((Fintype.card ι : ℝ) * (Bv + √(1 - t) * |p.1.2|))))
      ((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
    have hy : Integrable (fun y : ℝ =>
        Real.exp ((2 * ((Fintype.card ι : ℝ) * √(1 - t))) * |y|)) (gaussianReal 0 v) :=
      integrable_exp_mul_abs_gaussianReal _
    have hy0 : Integrable (fun ω : SmartPathDisorder N M =>
        Real.exp ((2 * ((Fintype.card ι : ℝ) * √(1 - t))) * |ω.2|))
        (smartPathDisorder Pold v) := hy.comp_snd (Pold.prod (Measure.pi fun _ : Fin M =>
          gaussianReal 0 1))
    refine ((hy0.comp_fst (Measure.pi fun _ : Fin M => gaussianReal 0 1)).const_mul
      (Real.exp (2 * ((Fintype.card ι : ℝ) * Bv)))).congr (ae_of_all _ fun p => ?_)
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = |1 / ((N : ℝ) + 1)| * J.card * M * D + J.card * (α * D) :=
    ⟨_, rfl⟩
  have hδ : ∀ (p : SmartPathDisorder N M × (Fin M → ℝ)) (a : SmartPathState N M × (Fin M → ℝ)),
      |cavityFieldEnergyBg (interpFieldEnergy (1 / ((N : ℝ) + 1)) u γ J 1) J t q φ (Real.pi / 2)
          p.1 p.2 a -
        cavityFieldEnergyBg (interpFieldEnergy (1 / ((N : ℝ) + 1)) u γ J 0) J t q φ (Real.pi / 2)
          p.1 p.2 a| ≤ δ := fun p a => by
    rw [cavityFieldEnergyBg_def, cavityFieldEnergyBg_def, add_sub_add_left_eq_sub, hδdef]
    exact abs_interpFieldEnergy_sub_le hu.abs_le hγb _
  have hspin : Measurable fun b : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (ι → SmartPathState N M × (Fin M → ℝ)) => fun r : ι => (b.2 r).1.1 :=
    measurable_pi_iff.2 fun r => by fun_prop
  have hY : Measurable fun b : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (ι → SmartPathState N M × (Fin M → ℝ)) =>
      fun r : ι => cavityFieldVecBg J t q φ (Real.pi / 2) b.1.1 b.1.2 (b.2 r) :=
    measurable_pi_iff.2 fun r => measurable_cavityFieldVecBg_comp J t q φ _
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
      ((measurable_pi_apply r).comp measurable_snd)
  have hΦm : Measurable (uncurry fun (p : SmartPathDisorder N M × (Fin M → ℝ))
      (σ : ι → SmartPathState N M × (Fin M → ℝ)) =>
      Φ (fun r => (σ r).1.1) (fun r => cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ r))) :=
    hΦ.comp (hspin.prodMk hY)
  have hφm : Measurable (uncurry fun (p : SmartPathDisorder N M × (Fin M → ℝ))
      (σ : ι → SmartPathState N M × (Fin M → ℝ)) => |f (fun r => (σ r).1.1)|) :=
    continuous_abs.measurable.comp ((measurable_of_finite f).comp hspin)
  obtain ⟨C, hC⟩ := (Set.finite_range fun σ => |f σ|).bddAbove
  have hneZ : NeZero ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    Measure.prod.instNeZero _ _
  have hseg := abs_integral_integral_pi_tilted_sub_le_of_segment (R := ι)
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (E₀ := fun (p : SmartPathDisorder N M × (Fin M → ℝ))
      (x : SmartPathState N M × (Fin M → ℝ)) => cavityFieldEnergyBg
        (interpFieldEnergy (1 / ((N : ℝ) + 1)) u γ J 0) J t q φ (Real.pi / 2) p.1 p.2 x)
    (E₁ := fun (p : SmartPathDisorder N M × (Fin M → ℝ))
      (x : SmartPathState N M × (Fin M → ℝ)) => cavityFieldEnergyBg
        (interpFieldEnergy (1 / ((N : ℝ) + 1)) u γ J 1) J t q φ (Real.pi / 2) p.1 p.2 x)
    hE0m hE1m (A := fun p => Bv + √(1 - t) * |p.1.2|)
    (fun p a => abs_cavityFieldEnergyBg_le (fun S => hEb 0 ⟨le_rfl, zero_le_one⟩ S) J t q φ _
      p.1 p.2 a)
    (fun p a => abs_cavityFieldEnergyBg_le (fun S => hEb 1 ⟨zero_le_one, le_rfl⟩ S) J t q φ _
      p.1 p.2 a)
    hAint hδ
    (Φ := fun p σ => Φ (fun r => (σ r).1.1)
      (fun r => cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ r)))
    (φ := fun p σ => |f (fun r => (σ r).1.1)|) hΦm hφm
    (fun p σ => hΦf _ _) (C := C) (fun p σ => hC ⟨fun r => (σ r).1.1, rfl⟩)
  have hG (p : SmartPathDisorder N M × (Fin M → ℝ))
      (σ : ι → SmartPathState N M × (Fin M → ℝ)) :
      ∑ i, (cavityFieldEnergyBg (interpFieldEnergy (1 / ((N : ℝ) + 1)) u γ J 1) J t q φ
          (Real.pi / 2) p.1 p.2 (σ i) -
        cavityFieldEnergyBg (interpFieldEnergy (1 / ((N : ℝ) + 1)) u γ J 0) J t q φ
          (Real.pi / 2) p.1 p.2 (σ i)) =
      ∑ r, (interpFieldEnergy (1 / ((N : ℝ) + 1)) u γ J 1
          (fun k => cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ r) k) -
        interpFieldEnergy (1 / ((N : ℝ) + 1)) u γ J 0
          (fun k => cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ r) k)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [cavityFieldEnergyBg_def, cavityFieldEnergyBg_def, add_sub_add_left_eq_sub]
  have h7 := integral_integral_pi_tilted_interp_zero_spinBg (R := ι) (u := u)
    (c := 1 / ((N : ℝ) + 1)) hu.measurable_uncurry hu.abs_le hγm hγb (ρ := ρ) J t q φ
    (P := smartPathDisorder Pold v) (fun s => f s ^ 2)
  have h11 := integral_integral_pi_tilted_interp_zero_speed_sq_leBg hu hsymm (R := ι) (J := J)
    (K := Jᶜ) rfl hc0 hα' hγm hγb (q := q) t φ (ρ := ρ) (P := smartPathDisorder Pold v)
    (Sb := L₁ * (α * D) ^ 2 * 𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
      fun z => bgEff[M, VK[(1 / ((N : ℝ) + 1)), u, Jᶜ], q, φ, z], t,
      (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] +
      K₁ / ((N : ℝ) + 1)) hSb'
  simp only [sq_abs, hG] at hseg
  rw [h7] at hseg
  have hj : (J.card : ℝ) ≤ 3 := by exact_mod_cast hJ
  have hδ6 : δ ≤ 6 := by
    have h1 : |1 / ((N : ℝ) + 1)| * J.card * M * D ≤ 3 := by
      have : |1 / ((N : ℝ) + 1)| * J.card * M * D =
          (J.card : ℝ) * ((M : ℝ) / ((N : ℝ) + 1) * D) := by
        rw [abs_of_nonneg hc0]; ring
      rw [this]
      calc (J.card : ℝ) * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 3 * 1 :=
            mul_le_mul hj hMD hP0 (by norm_num)
        _ = 3 := by norm_num
    have h2 : (J.card : ℝ) * (α * D) ≤ 3 := by
      calc (J.card : ℝ) * (α * D) ≤ 3 * 1 := mul_le_mul hj hαD1 (by positivity) (by norm_num)
        _ = 3 := by norm_num
    rw [hδdef]; linarith
  exact abs_le_of_segment_speed_bound hL₁ hK₁ (Fintype.card ι) (j := J.card) (a := α * D) (δ := δ)
    (Q := 𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
      fun z => bgEff[M, VK[(1 / ((N : ℝ) + 1)), u, Jᶜ], q, φ, z], t,
      (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)])
    (m := (N : ℝ) + 1) (Nat.cast_nonneg _) hj
    (mul_nonneg hα0 hD) hαD1 hδ6 hQ0 (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) h11 hseg

/-- **(5.76) for a general observable: the cavity average at `s = 1` is within the error of the
average at `s = 0`.** There are universal constants `c₀ ≥ 1, L` such that, for a symmetric
two-body potential, `n` replicas and the removed set `J` (`|J| ≤ 3`, `K = Jᶜ` active), with the
density bound `c₀ M D / (N + 1) ≤ 1` on all `M` constraints, any observable `Φ(σ, Y)` of the spins
and of the interpolated fields dominated by a spin observable `|f|`:
`|ν_{t,0}(Φ) - ν^{(0)}(Φ)| ≤ Lⁿ α D (E⟨f²⟩)^{1/2} (E⟨(R₁₂-q)²⟩)^{1/2} + K/√(N+1) (E⟨f²⟩)^{1/2}`,
where `ν^{(0)}` is the `s = 0` average (energy `𝓔(0)`, independent factors).
Proof: the case `φ = 0`, `ρ` the counting measure of `exists_abs_integral_cavityBg_interp_sub_le`
(cavity of Section 5.3 by `cavityFieldVec_eq_bg`, `cavityFieldEnergy_eq_bg`; effective energy `V` by
`bgEff_zero`).  The error is `K/√(N+1)`, not the book's `K/N`. -/
theorem exists_abs_integral_cavity_interp_sub_le :
    ∃ c₀ L : ℝ, 1 ≤ c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      (∀ x y, u x y = u y x) → ∀ n : ℕ, ∃ Kc : ℝ, 0 ≤ Kc ∧
      ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ {N M : ℕ} {J K : Finset (Fin M)},
      K = Jᶜ → J.card ≤ 3 → ∀ {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold],
      (∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) → Pold.map (fun g l => g (π l)) = Pold) →
      (∀ k ∈ K, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ))) →
      (∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0) {α : ℝ},
      α = K.card / ((N : ℝ) + 1) → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 → ∀ {t q : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      ∀ {Φ : (ι → PerceptronSpin N) → (ι → Fin M → ℝ) → ℝ}
        {f : (ι → PerceptronSpin N) → ℝ}, Measurable (uncurry Φ) →
      (∀ σ Y, |Φ σ Y| ≤ |f σ|) →
      |𝔼ν⟨Φ (fun r => (σ r).1.1) (fun r => cavityFieldVec J t q (Real.pi / 2) p.1 p.2 (σ r))⟩[
            p, σ; ι, interpFieldEnergy (1 / ((N : ℝ) + 1)) u γ J 1, J, t, q, Real.pi / 2,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
        𝔼ν⟨Φ (fun r => (σ r).1.1) (fun r => cavityFieldVec J t q (Real.pi / 2) p.1 p.2 (σ r))⟩[
            p, σ; ι, interpFieldEnergy (1 / ((N : ℝ) + 1)) u γ J 0, J, t, q, Real.pi / 2,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]| ≤
        L ^ n * (α * D) *
          √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, VK[1 / ((N : ℝ) + 1), u, K], t,
              smartPathDisorder Pold v]) *
          √(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; VK[1 / ((N : ℝ) + 1), u, K], t,
              smartPathDisorder Pold v]) +
        Kc / √((N : ℝ) + 1) *
          √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, VK[1 / ((N : ℝ) + 1), u, K], t,
              smartPathDisorder Pold v]) := by
  obtain ⟨c₀, L, hc₀, hL, H⟩ := exists_abs_integral_cavityBg_interp_sub_le
  refine ⟨c₀, L, hc₀, hL, fun {u w w₁ D} hu hsymm n => ?_⟩
  obtain ⟨Kc, hKc, Hn⟩ := H hu hsymm n
  refine ⟨Kc, hKc, fun {ι} _ hn {N M J K} hKJ hJ {Pold} _ hexch hstd hint v {α} hα hαD {t q} ht hq
    {γ} hγm hγfix {Φ f} hΦ hΦf => ?_⟩
  have h := Hn hn hKJ hJ hexch hstd hint v hα hαD (ρ := Measure.count) (t := t) (q := q)
    (φ := 0) ht hq hγm hγfix hΦ hΦf
  have hE : ∀ (V : (Fin M → ℝ) → ℝ) (p : SmartPathDisorder N M × (Fin M → ℝ)),
      cavityFieldEnergyBg V J t q 0 (Real.pi / 2) p.1 p.2 =
        cavityFieldEnergy V J t q (Real.pi / 2) p.1 p.2 := fun V p =>
    funext fun x => (cavityFieldEnergy_eq_bg V J t q (Real.pi / 2) p.1 p.2 x).symm
  have hF : ∀ (p : SmartPathDisorder N M × (Fin M → ℝ)) (a : SmartPathState N M × (Fin M → ℝ)),
      cavityFieldVecBg J t q 0 (Real.pi / 2) p.1 p.2 a =
        cavityFieldVec J t q (Real.pi / 2) p.1 p.2 a := fun p a =>
    (cavityFieldVec_eq_bg J t q (Real.pi / 2) p.1 p.2 a).symm
  have e1 : ∀ V : (Fin M → ℝ) → ℝ,
      𝔼νBg⟨Φ (fun r => (σ r).1.1)
          (fun r => cavityFieldVecBg J t q 0 (Real.pi / 2) p.1 p.2 (σ r))⟩[
          p, σ; Measure.count, ι, V, J, t, q, 0, Real.pi / 2,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
        𝔼ν⟨Φ (fun r => (σ r).1.1) (fun r => cavityFieldVec J t q (Real.pi / 2) p.1 p.2 (σ r))⟩[
          p, σ; ι, V, J, t, q, Real.pi / 2,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] :=
    fun V => by simp only [hE, hF]; rfl
  have hf2 : 𝔼ρ⟨f (fun r => (σ r).1) ^ 2⟩[p, σ; Measure.count, ι,
        fun z => bgEff[M, VK[1 / ((N : ℝ) + 1), u, K], q, 0, z], t,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, VK[1 / ((N : ℝ) + 1), u, K], t,
        smartPathDisorder Pold v] :=
    integral_integral_pi_tilted_smartPathFieldEnergy_zero_angle (ρ := Measure.count)
      (VK[1 / ((N : ℝ) + 1), u, K]) q t (fun _ τ => f (fun r => (τ r).1) ^ 2)
      (smartPathDisorder Pold v)
  have hR : 𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; Measure.count, Fin 2,
        fun z => bgEff[M, VK[1 / ((N : ℝ) + 1), u, K], q, 0, z], t,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; VK[1 / ((N : ℝ) + 1), u, K], t, smartPathDisorder Pold v] :=
    integral_integral_pi_tilted_smartPathFieldEnergy_zero_angle (ρ := Measure.count)
      (VK[1 / ((N : ℝ) + 1), u, K]) q t (fun ω τ => R₁₂[N, τ, q] ^ 2) (smartPathDisorder Pold v)
  rw [e1, e1, hf2, hR] at h
  exact h

/-- **Proposition 5.5.1, (5.69).** With `ν_{t,0}(f)` the cavity average of `f` at the angle `π / 2`
(`v = 0`) for the full energy `pairFieldEnergy` and `E⟨·⟩_{t,~}` the smart-path average of the
deleted system `K = Jᶜ`: `|ν_{t,0}(f) - E⟨f⟩_{t,~}| ≤ Lⁿ α D (E⟨f²⟩)^{1/2} (E⟨(R₁₂-q)²⟩)^{1/2} +
K/√N (E⟨f²⟩)^{1/2}` (the book writes `⟨f⟩_{t,~}` without `E`, and `K/N`; see DESIGN.md).
The `n` replicas are indexed by any finite type `ι` with `Fintype.card ι = n`. -/
theorem exists_abs_sub_integral_cavity_le_of_card :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      (∀ x y, u x y = u y x) → ∀ n : ℕ, ∃ Kc : ℝ, 0 ≤ Kc ∧
      ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ {N M : ℕ} {J K : Finset (Fin M)},
      K = Jᶜ → J.card ≤ 3 → ∀ {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold],
      (∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) → Pold.map (fun g l => g (π l)) = Pold) →
      (∀ k ∈ K, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ))) →
      (∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0) {α : ℝ},
      α = K.card / ((N : ℝ) + 1) → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 → ∀ {t q : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      ∀ f : (ι → PerceptronSpin N) → ℝ,
      |𝔼ν⟨f (fun r => (σ r).1.1)⟩[p, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q,
            Real.pi / 2,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
        𝔼ᴿ⟨f (fun r => (σ r).1)⟩[ω, σ; ι, VK[1 / ((N : ℝ) + 1), u, K], t,
            smartPathDisorder Pold v]| ≤
        L ^ n * (α * D) *
          √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, VK[1 / ((N : ℝ) + 1), u, K], t,
              smartPathDisorder Pold v]) *
          √(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; VK[1 / ((N : ℝ) + 1), u, K], t,
              smartPathDisorder Pold v]) +
        Kc / √((N : ℝ) + 1) *
          √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, VK[1 / ((N : ℝ) + 1), u, K], t,
              smartPathDisorder Pold v]) := by
  obtain ⟨c₀, L, hc₀, hL, h⟩ := exists_abs_integral_cavity_interp_sub_le
  refine ⟨c₀, L, by linarith, hL, fun {u w w₁ D} hu hsymm n => ?_⟩
  obtain ⟨Kc, hKc, hK⟩ := h hu hsymm n
  refine ⟨Kc, hKc, fun {ι} _ hn {N M J K} hKJ hJ {Pold} _ hexch hstd hint v {α} hα hαD {t q} ht hq
    {γ} hγm hγfix f => ?_⟩
  have hKJ' := hKJ
  subst hKJ
  have h1 := hK hn hKJ' hJ hexch hstd hint v hα hαD ht hq hγm hγfix
    (Φ := fun σ _ => f σ) (f := f) (by fun_prop) (fun σ Y => le_rfl)
  have hγb : ∀ y, |γ y| ≤ α * D := fun y => by
    rw [hγfix y]
    exact abs_tiltedFieldOperator_le (by rw [hα]; positivity) hu.abs_le _ y
  rw [interpFieldEnergy_one] at h1
  rw [integral_integral_pi_tilted_interp_zero_spin (c := 1 / ((N : ℝ) + 1)) hγm hγb J t q v f]
    at h1
  exact h1

/-- **Proposition 5.5.1, (5.70).** With `B_0` of (5.36) at the angle `π / 2`, `J = {k₀, k₁, k₂}`
and `r*` of (5.67):
`|ν_{t,0}(α² B_0 f) - r* E⟨f⟩_{t,~}| ≤ Lⁿ α D (E⟨f²⟩)^{1/2} (E⟨(R₁₂-q)²⟩)^{1/2}
+ K/√N (E⟨f²⟩)^{1/2}`.
The factor `α²` is placed inside the observable (linearity). The `n` replicas are indexed by any
finite type `ι` with `Fintype.card ι = n`; `r₁ ≠ r₂` lie in `ι`. -/
theorem exists_abs_sub_integral_cavity_pairTriple_le_of_card :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      (∀ x y, u x y = u y x) → ∀ n : ℕ, ∃ Kc : ℝ, 0 ≤ Kc ∧
      ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M}
      {r₁ r₂ : ι} {J K : Finset (Fin M)}, J = {k₀, k₁, k₂} → K = Jᶜ → k₀ ≠ k₁ → k₀ ≠ k₂ →
      k₁ ≠ k₂ → r₁ ≠ r₂ → ∀ {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold],
      (∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) → Pold.map (fun g l => g (π l)) = Pold) →
      (∀ k ∈ K, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ))) →
      (∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0) {α : ℝ},
      α = K.card / ((N : ℝ) + 1) → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 → ∀ {t q : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      ∀ f : (ι → PerceptronSpin N) → ℝ,
      |𝔼ν⟨α ^ 2 * pairTripleWeight w J t q (Real.pi / 2) k₀ k₁ k₂ r₁ r₂ p σ *
            f (fun r => (σ r).1.1)⟩[p, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q,
            Real.pi / 2,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
        (∫ z, (∫ ξ, deriv γ (√q * z + √(1 - q) * ξ)
            ∂((gaussianReal 0 1).tilted fun ξ => γ (√q * z + √(1 - q) * ξ))) ^ 2
          ∂(gaussianReal 0 1)) *
        𝔼ᴿ⟨f (fun r => (σ r).1)⟩[ω, σ; ι, VK[1 / ((N : ℝ) + 1), u, K], t,
            smartPathDisorder Pold v]| ≤
        L ^ n * (α * D) *
          √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, VK[1 / ((N : ℝ) + 1), u, K], t,
              smartPathDisorder Pold v]) *
          √(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; VK[1 / ((N : ℝ) + 1), u, K], t,
              smartPathDisorder Pold v]) +
        Kc / √((N : ℝ) + 1) *
          √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, VK[1 / ((N : ℝ) + 1), u, K], t,
              smartPathDisorder Pold v]) := by
  obtain ⟨c₀, L, hc₀, hL, h⟩ := exists_abs_integral_cavity_interp_sub_le
  refine ⟨c₀, L, by linarith, hL, fun {u w w₁ D} hu hsymm n => ?_⟩
  obtain ⟨Kc, hKc, hK⟩ := h hu hsymm n
  refine ⟨Kc, hKc, fun {ι} _ hn {N M k₀ k₁ k₂ r₁ r₂ J K} hJ hKJ h01 h02 h12 hr {Pold} _ hexch hstd
    hint v {α} hα hαD {t q} ht hq {γ} hγm hγfix f => ?_⟩
  have hKJ' := hKJ
  have hJ' := hJ
  subst hKJ hJ
  have hD : 0 ≤ D := hu.D_nonneg
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hαM : α ≤ (M : ℝ) / ((N : ℝ) + 1) := by
    rw [hα]
    gcongr
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin M)
  have hαD1 : α * D ≤ 1 := by
    have h0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) * D := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hαM hD]
  have h1 := hK hn hKJ' (Finset.card_le_three) hexch hstd hint v hα hαD ht hq hγm hγfix
    (Φ := fun σ Y => α ^ 2 * (w (Y r₁ k₀) (Y r₁ k₁) * w (Y r₂ k₀) (Y r₂ k₂)) * f σ) (f := f)
    (by
      have hm := hu.measurable_partial
      have hY (r : ι) (k : Fin M) : Measurable fun p : (ι → PerceptronSpin N) ×
          (ι → Fin M → ℝ) => p.2 r k := by fun_prop
      exact ((measurable_const.mul (((hm.comp ((hY r₁ k₀).prodMk (hY r₁ k₁))).mul
        (hm.comp ((hY r₂ k₀).prodMk (hY r₂ k₂)))))).mul
          ((measurable_of_finite f).comp measurable_fst)))
    (fun σ Y => by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (abs_sq_mul_mul_le hu.abs_partial_le hαD1 hα0 _ _ _ _))
  rw [interpFieldEnergy_one] at h1
  have h3 := integral_integral_pi_tilted_interp_zero_pairTriple (c := 1 / ((N : ℝ) + 1)) hu hγm
    hγfix (J := {k₀, k₁, k₂}) (k₀ := k₀) (k₁ := k₁) (k₂ := k₂) (by simp) (by simp) (by simp)
    h01 h02 h12 hr t v (Pold := Pold) f
  rw [← h3]
  exact h1

end SpinGlasses
