/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.PairTripleKernelBound

/-!
# Corollary 5.5.3: the time derivative of `ν_t(f)` for two replicas

Talagrand, *Spin Glasses* Vol. I, Section 5.5, Corollary 5.5.3, (5.80).  For `t ∈ (0, 1)` and a
spin observable `f` of two replicas, the derivative `d/dt ν_t(f)` is bounded by
`L a² D ν(f²)^{1/2} ν((R₁₂ - q)²)^{1/2} + (Kc/√(N+1) + L ρ) ν(f²)^{1/2}`, `a = M/(N+1)`, with
`ν = ν_1` the end of the smart path (the original Gibbs measure).

* `SpinGlasses.exists_abs_pairTerm_le`: each pair term of (5.22) is bounded by (5.77) applied to
  four replicas `Option (Option (Fin 2))` and `F̃ = f ∘ (some ∘ some)`;
* `SpinGlasses.abs_deriv_le_arith_five_five_three`: the constant bookkeeping, `ν_t ≤ e^{16} ν_1`
  on nonnegative two-replica observables (5.19);
* `SpinGlasses.exists_abs_deriv_integral_le`: **(5.80)**, from `abs_deriv_sub_pairCombination_le`
  (5.14), (5.22), the eight pair terms with weights `1, -2, 3` and the two lemmas above.

The book has `v = r = α r*` exactly and the error `K/N`; the extra `ρ ≥ |v - α r*|` is needed in
(5.83) where the real parameter `α` is only `O(1/N)`-close to `|K|/(N+1)`, and the error is
`Kc/√N` (plan §10).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-- **(5.77) in the form used by (5.80).**  Each pair term `T(i, j)`, `i ≠ j`, of
`abs_deriv_sub_pairCombination_le` is bounded by
`L α² D ν_t(f²)^{1/2} ν_t((R₁₂-q)²)^{1/2} + (Kc/√(N+1) + L ρ) ν_t(f²)^{1/2}`, where `ρ` bounds
`|v - α r*|` (the book has `v = r = α r*` exactly; the extra `ρ` is the price of the real parameter
`α` being only `O(1/N)`-close to `|K|/(N+1)`).
Proof: `exists_abs_sub_pairTripleKernel_le` for `ι = Option (Option (Fin 2))` (`n = 4`) and
`F̃`; replace `α³ → a³` (`|a³ - α³| ≤ 3 a² (3/(N+1))`, `|C| ≤ D² ν_t(|F̃|)`) and `α r* → v`
(`|a r* - v| ≤ ρ + (a - α) r*`, `r* ≤ (αD)²`); `ν_t(|F̃|) ≤ ν_t(F̃²)^{1/2}`; the marginal identity
`ν_t(F̃²) = ν_t(f²)` over `Fin 2` is `MeasureTheory.integral_pi_comp_injective` with
`ρ = some ∘ some`. -/
theorem exists_abs_pairTerm_le :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {J K : Finset (Fin M)},
      J = {k₀, k₁, k₂} → K = Jᶜ → k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → ∀ (v : ℝ≥0) {α ρ : ℝ},
      α = K.card / ((N : ℝ) + 1) → 0 ≤ ρ → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      1 ≤ D → ∀ {t q : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      |(v : ℝ) - α * rStar[q, γ]| ≤ ρ → ∀ f : (Fin 2 → PerceptronSpin N) → ℝ,
      ∀ T : Option (Option (Fin 2)) → Option (Option (Fin 2)) → ℝ,
      (∀ i j : Option (Option (Fin 2)), T i j =
      ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 *
          𝔼ᴿ⟨f (fun r => (σ (some (some r))).1) * pairTripleKernel w t ω k₀ k₁ k₂ (σ i) (σ j)⟩[
            ω, σ; Option (Option (Fin 2)), pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
            smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v] -
        (v : ℝ) * 𝔼ᴿ⟨f (fun r => (σ (some (some r))).1) * lastSpinKernel (σ i) (σ j)⟩[
            ω, σ; Option (Option (Fin 2)), pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
            smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v]) →
      ∀ i j : Option (Option (Fin 2)), i ≠ j → |T i j| ≤
        L * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 * D *
          √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
            smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v]) *
          √(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
            smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v]) +
        (Kc / √((N : ℝ) + 1) + L * ρ) *
          √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
            smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v]) := by
  obtain ⟨c1, L1, hc1, hL1, H⟩ := exists_abs_sub_pairTripleKernel_le
  refine ⟨max c1 1, max (L1 ^ 4) 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    zero_le_one.trans (le_max_right _ _), ?_⟩
  intro u w w₁ w₂ w₁₁ w₁₂ w₂₂ D hu hsymm
  have hP := hu.toPairPotential
  obtain ⟨Kc1, hKc1, Hn⟩ := H hu hsymm 4
  refine ⟨Kc1 + 9, by positivity, ?_⟩
  intro N M k₀ k₁ k₂ J K hJ hK h01 h02 h12 v α ρ hα hρ hc hD1 t q ht hq γ hγm hγ hr f T hT i j hij
  have hD : 0 ≤ D := hP.D_nonneg
  have hm0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hJcard : J.card = 3 := by
    rw [hJ]; exact Finset.card_eq_three.2 ⟨k₀, k₁, k₂, h01, h02, h12, rfl⟩
  have hKcard : K.card + 3 = M := by
    have h3 : J.card ≤ M := by simpa using Finset.card_le_univ J
    rw [hK, Finset.card_compl, Fintype.card_fin]
    omega
  have haM0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) := by positivity
  have haD : (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 :=
    (le_mul_of_one_le_left (mul_nonneg haM0 hD) (le_max_right c1 1)).trans hc
  have hc1' : c1 * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg haM0 hD)).trans hc
  have h77 := Hn (ι := Option (Option (Fin 2))) (by simp) hJ hK h01 h02 h12 hij v hα hc1' hD1 ht
    hq hγm hγ (fun s => f fun r => s (some (some r)))
  rw [hT i j]
  exact abs_pairTerm_le_of_pairTripleKernel_le (R := Fin 2) (ρ' := fun r => some (some r))
    (fun _ _ h => by simpa using h) hP hKcard v hα hρ haD hr (Real.sqrt_nonneg _)
    (le_max_left _ _) (le_max_right _ _) f i j h77

/-- Arithmetic of the constants in Corollary 5.5.3: `8 (L a² D X Y + (K/s + L ρ) X) + 8·4 D²a²/m X`
with `X, Y` at time `t` bounded by `e⁸` times the ones at time `1`. -/
theorem abs_deriv_le_arith_five_five_three {L Kc a D ρ s m X Y X1 Y1 E : ℝ} (hL : 0 ≤ L)
    (hK : 0 ≤ Kc) (ha : 0 ≤ a) (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hs : 0 < s) (hsm : s ≤ m)
    (haD : a * D ≤ 1) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hX1 : X ≤ Real.exp 8 * X1)
    (hY1 : Y ≤ Real.exp 8 * Y1) (hX10 : 0 ≤ X1)
    (hE : E ≤ 8 * (L * a ^ 2 * D * X * Y + (Kc / s + L * ρ) * X) + 8 * 4 * D ^ 2 * a ^ 2 / m * X) :
    E ≤ 8 * L * Real.exp 16 * a ^ 2 * D * X1 * Y1 +
      ((8 * Kc + 32) * Real.exp 8 / s + 8 * L * Real.exp 16 * ρ) * X1 := by
  have hm : 0 < m := hs.trans_le hsm
  have e8 : 1 ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
  have e16 : Real.exp 16 = Real.exp 8 * Real.exp 8 := by rw [← Real.exp_add]; norm_num
  have hXY : X * Y ≤ Real.exp 16 * (X1 * Y1) := by
    rw [e16]
    calc X * Y ≤ (Real.exp 8 * X1) * (Real.exp 8 * Y1) := mul_le_mul hX1 hY1 hY (by positivity)
      _ = _ := by ring
  have h1 : L * a ^ 2 * D * X * Y ≤ L * Real.exp 16 * a ^ 2 * D * X1 * Y1 := by
    have := mul_le_mul_of_nonneg_left hXY (mul_nonneg (mul_nonneg hL (sq_nonneg a)) hD)
    calc L * a ^ 2 * D * X * Y = L * a ^ 2 * D * (X * Y) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have h2 : (Kc / s + L * ρ) * X ≤ (Kc / s + L * ρ) * (Real.exp 8 * X1) :=
    mul_le_mul_of_nonneg_left hX1 (by positivity)
  have h3 : 8 * 4 * D ^ 2 * a ^ 2 / m * X ≤ 32 / s * (Real.exp 8 * X1) := by
    have hDa : D ^ 2 * a ^ 2 ≤ 1 := by
      have : D ^ 2 * a ^ 2 = (a * D) ^ 2 := by ring
      rw [this]; exact pow_le_one₀ (by positivity) haD
    have h32 : 8 * 4 * D ^ 2 * a ^ 2 / m ≤ 32 / s := by
      rw [div_le_div_iff₀ hm hs]
      nlinarith [mul_nonneg hs.le (sq_nonneg D),
        mul_nonneg (mul_nonneg hs.le (sq_nonneg D)) (sq_nonneg a)]
    exact mul_le_mul h32 hX1 hX (by positivity)
  have hKe : (Kc / s + L * ρ) * (Real.exp 8 * X1) ≤
      (Kc * Real.exp 8 / s + L * Real.exp 16 * ρ) * X1 := by
    have : (Kc / s + L * ρ) * (Real.exp 8 * X1) =
        (Kc * Real.exp 8 / s + L * ρ * Real.exp 8) * X1 := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) hX10
    rw [e16]
    have h0 : 0 ≤ L * ρ := mul_nonneg hL hρ
    have h := mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ Real.exp 8))
      (by linarith : 0 ≤ Real.exp 8 - 1)
    nlinarith [h]
  have h8 : 32 / s * (Real.exp 8 * X1) = 32 * Real.exp 8 / s * X1 := by ring
  calc E ≤ _ := hE
    _ ≤ 8 * (L * Real.exp 16 * a ^ 2 * D * X1 * Y1 +
        (Kc * Real.exp 8 / s + L * Real.exp 16 * ρ) * X1) + 32 / s * (Real.exp 8 * X1) := by
      have h2' := h2.trans hKe
      linarith [hE, h1, h2', h3]
    _ = _ := by rw [h8]; ring


/-- **Corollary 5.5.3 (5.80).**  Let `t ∈ (0, 1)`, `f` a spin observable of two replicas and
`ν = ν_1` the end of the smart path (the original Gibbs measure, by
`integral_integral_pi_pairFieldEnergy_one_eq`).  Then
`|ν_t'(f)| ≤ L a² D ν(f²)^{1/2} ν((R₁₂-q)²)^{1/2} + (Kc/√(N+1) + L ρ) ν(f²)^{1/2}`, `a = M/(N+1)`.
The book has `v = r = α r*` exactly (so `ρ = 0`) and `K/N`; the extra `ρ` is needed for the
application to (5.83) where the real parameter `α` is only `O(1/N)` close to `|K|/(N+1)`.
Proof: `abs_deriv_sub_pairCombination_le`, then the eight pair terms (weights `1, -2, 3`;
`abs_replicaPairCombination_scalar_le`, constant `2 n² = 8`) are bounded by
`exists_abs_pairTerm_le`, and `ν_t` is replaced by `ν_1` by (5.19)
(`integral_integral_pi_pairFieldEnergy_le_exp_mul`, `ν_t(h) ≤ e^{16} ν_1(h)` for `h ≥ 0` over two
replicas; needs `D² a³ ≤ 1`, `v ≤ 1`).
The arithmetic is `abs_deriv_le_arith_five_five_three`. -/
theorem exists_abs_deriv_integral_le :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {J K : Finset (Fin M)},
      J = {k₀, k₁, k₂} → K = Jᶜ → k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → ∀ (v : ℝ≥0) {α ρ : ℝ},
      α = K.card / ((N : ℝ) + 1) → 0 ≤ ρ → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      1 ≤ D → (v : ℝ) ≤ 1 → ∀ {t q : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
      q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      |(v : ℝ) - α * rStar[q, γ]| ≤ ρ → ∀ f : (Fin 2 → PerceptronSpin N) → ℝ,
      |deriv (fun s => 𝔼ᴿ⟨f (fun r => (σ r).1)⟩[ω, σ; Fin 2,
          pairFieldEnergy (1 / ((N : ℝ) + 1)) u, s,
          smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v]) t| ≤
        L * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 * D *
          √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
            smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v]) *
          √(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
            smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v]) +
        (Kc / √((N : ℝ) + 1) + L * ρ) *
          √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
            smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v]) := by
  obtain ⟨c1, L1, hc1, hL1, H⟩ := exists_abs_pairTerm_le
  refine ⟨max c1 2, 8 * L1 * Real.exp 16, lt_of_lt_of_le two_pos (le_max_right _ _),
    mul_nonneg (mul_nonneg (by norm_num) hL1) (Real.exp_pos _).le, ?_⟩
  intro u w w₁ w₂ w₁₁ w₁₂ w₂₂ D hu hsymm
  have hP := hu.toPairPotential
  obtain ⟨Kc1, hKc1, Hn⟩ := H hu hsymm
  refine ⟨(8 * Kc1 + 32) * Real.exp 8, mul_nonneg (by positivity) (Real.exp_pos _).le, ?_⟩
  intro N M k₀ k₁ k₂ J K hJ hK h01 h02 h12 v α ρ hα hρ hc hD1 hv1 t q ht hq γ hγm hγ hr f
  have hD : 0 ≤ D := hP.D_nonneg
  have hm0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have haM0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) := by positivity
  have hc2 : (2 : ℝ) ≤ max c1 2 := le_max_right _ _
  have haD2 : (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 / 2 := by
    have h0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) * D := mul_nonneg haM0 hD
    nlinarith
  have hM : (M : ℝ) / ((N : ℝ) + 1) ≤ 2 := by
    have h1 : (M : ℝ) / ((N : ℝ) + 1) ≤ (M : ℝ) / ((N : ℝ) + 1) * D :=
      le_mul_of_one_le_right haM0 hD1
    linarith
  have hc1' : c1 * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _)) (mul_nonneg haM0 hD)).trans hc
  have h519 : D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 ≤ 1 := by
    have e : D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 =
        ((M : ℝ) / ((N : ℝ) + 1) * D) ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) := by ring
    rw [e]
    have h0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) * D := mul_nonneg haM0 hD
    nlinarith
  have hA := abs_deriv_sub_pairCombination_le hP h01 h02 h12 v ht f (fun i j => _)
    (fun _ _ => rfl)
  have hpair := fun i j (hij : i ≠ j) => Hn hJ hK h01 h02 h12 v hα hρ hc1' hD1
    ⟨ht.1.le, ht.2.le⟩ hq hγm hγ hr f _ (fun _ _ => rfl) i j hij
  have hscal := abs_replicaPairCombination_scalar_le _ hpair
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  have e16 : (4 : ℝ) * (Fintype.card (Fin 2) : ℝ) ^ 2 = 16 := by rw [hcard]; norm_num
  have hf2 := integral_integral_pi_pairFieldEnergy_le_exp_mul hP h519 hv1
    (ρ := (Measure.count : Measure (PerceptronSpin N)))
    (Pold := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (R := Fin 2) (fun s => f s ^ 2) (fun s => sq_nonneg _) (t := t) ⟨ht.1.le, ht.2.le⟩
  have hR2 := integral_integral_pi_pairFieldEnergy_le_exp_mul hP h519 hv1
    (ρ := (Measure.count : Measure (PerceptronSpin N)))
    (Pold := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (R := Fin 2) (fun s => (((∑ i, (((s 0).1 i : ℤ) : ℝ) * (((s 1).1 i : ℤ) : ℝ)) +
      (((s 0).2 : ℤ) : ℝ) * (((s 1).2 : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) ^ 2)
    (fun s => sq_nonneg _) (t := t) ⟨ht.1.le, ht.2.le⟩
  beta_reduce at hf2 hR2
  rw [← smartPathBase_eq] at hf2 hR2
  rw [e16] at hf2 hR2
  have hsm : √((N : ℝ) + 1) ≤ (N : ℝ) + 1 := by
    refine Real.sqrt_le_iff.2 ⟨hm0.le, ?_⟩
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hDa : (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 := by linarith
  refine le_of_le_of_eq (abs_deriv_le_arith_five_five_three (L := L1) (Kc := Kc1)
    (a := (M : ℝ) / ((N : ℝ) + 1)) (D := D) (ρ := ρ) (s := √((N : ℝ) + 1)) (m := (N : ℝ) + 1)
    hL1 hKc1 haM0 hD hρ (Real.sqrt_pos.2 hm0) hsm hDa (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (sqrt_le_exp_eight_mul hf2) (sqrt_le_exp_eight_mul hR2) (Real.sqrt_nonneg _) ?_) (by ring)
  rw [hcard] at hA hscal
  exact ((sub_le_iff_le_add.1 (abs_sub_abs_le_abs_sub _ _)).trans
    (add_le_add hA hscal)).trans_eq (by ring)

end SpinGlasses
