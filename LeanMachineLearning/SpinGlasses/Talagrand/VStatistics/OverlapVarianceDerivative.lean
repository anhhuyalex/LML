/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFirstMoment
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairAverageTilted
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceBase

/-!
# Section 5.5, second part: the derivative of the smart path at the pair-combination level

Talagrand, *Spin Glasses* Vol. I, Section 5.5, Corollary 5.5.3: preparation.

* `abs_deriv_sub_pairCombination_le`: (5.14) together with (5.22) at the level of the pair
  combination `∑_{r<r'} T(r, r') - n ∑_r T(r, ∗₁) + n (n + 1) / 2 T(∗₁, ∗₂)` of the pair terms
  `T(i, j) = a³ C_{i,j} - v ν_t(F̃ ε_i ε_j)`, for two replicas (`n = 2`);
* `abs_pairTerm_arith`: the real arithmetic that replaces `α³ → a³` and `α r* → v` in (5.77);
* `abs_pairTerm_le_of_pairTripleKernel_le`: (5.77) for the observable `f ∘ ρ'` gives the bound of
  (5.80) for the pair term `T(i, j)` (the book's `v = r = α r*` with the extra error `ρ`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-- **(5.14) + (5.22), at the level of the pair combination.** For `t ∈ (0, 1)`, the derivative of
`s ↦ ν_s(f)` (`f` a spin observable of two replicas) is, up to `K/(N+1)`, the pair combination
`∑_{r<r'} T(r, r') - 2 ∑_r T(r, ∗₁) + 3 T(∗₁, ∗₂)` of the pair terms
`T(i, j) = a³ C_{i,j} - v ν_t(F̃ ε_i ε_j)`, where `F̃ = f ∘ (some ∘ some)` is `f` viewed as an
observable of the four replicas `Option (Option (Fin 2))` and `a = M/(N+1)`.
Proof: `hasDerivAt_integral_integral_pi_pairFieldEnergy` (Prop 5.2.2, (5.14)), the combination
level (5.22) `abs_inv_mul_sum_integral_replicaPairAverage_pairFieldPartial_sub_le` and
`integral_replicaPairAverage_eq_combination` (integrability side goals: bounded kernels, finite
spin space). Error `8 n² D² a²/(N+1) ν_t(|f|)` is the one of (5.22) with `n = 2`. -/
theorem abs_deriv_sub_pairCombination_le {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) {N M : ℕ} {k₀ k₁ k₂ : Fin M} (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂)
    (h12 : k₁ ≠ k₂) (v : ℝ≥0) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (f : (Fin 2 → PerceptronSpin N) → ℝ)
    (T : Option (Option (Fin 2)) → Option (Option (Fin 2)) → ℝ) :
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
    |deriv (fun s => 𝔼ᴿ⟨f (fun r => (σ r).1)⟩[ω, σ; Fin 2,
          pairFieldEnergy (1 / ((N : ℝ) + 1)) u, s,
          smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v]) t -
        ((∑ p : Fin 2 × Fin 2 with p.1 < p.2, T (some (some p.1)) (some (some p.2))) -
          (Fintype.card (Fin 2) : ℝ) * (∑ r : Fin 2, T (some (some r)) (some none)) +
          (Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) + 1) / 2 *
            T (some none) none)| ≤
      8 * (Fintype.card (Fin 2) : ℝ) ^ 2 * D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 /
        ((N : ℝ) + 1) *
        √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
          smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v]) := by
  intro hT
  obtain ⟨Pold, hPold⟩ : ∃ Pold : Measure (Fin M → Fin N → ℝ),
      Pold = Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1 := ⟨_, rfl⟩
  rw [← hPold] at hT ⊢
  have hProb : IsProbabilityMeasure Pold := by rw [hPold]; infer_instance
  have hP : ∀ π : Equiv.Perm (Fin M),
      Pold.map (fun g : Fin M → Fin N → ℝ => fun l => g (π l)) = Pold := fun π => by
    rw [hPold]; exact gaussianRows_map_perm π
  have hPd : IsProbabilityMeasure (smartPathDisorder Pold v) := by
    rw [smartPathDisorder_eq]; infer_instance
  have hderiv := hasDerivAt_integral_integral_pi_pairFieldEnergy (R := Fin 2)
    (ρ := (Measure.count : Measure (PerceptronSpin N))) ht hu
    (1 / ((N : ℝ) + 1)) v (Pold := Pold) f
  rw [← smartPathBase_eq] at hderiv
  have h522 := abs_inv_mul_sum_integral_replicaPairAverage_pairFieldPartial_sub_le (R := Fin 2)
    (t := t) hu v hP h01 h02 h12 f
  dsimp only at h522
  have hprob (ω : SmartPathDisorder N M) : IsProbabilityMeasure ((smartPathBase N M).tilted
      (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω)) :=
    isProbabilityMeasure_tilted_smartPathFieldEnergy
      (hu.toField (M := M) (1 / ((N : ℝ) + 1))).measurable (hu.toField _).le ω t
  have hE := measurable_smartPathFieldEnergy (N := N)
    (hu.toField (M := M) (1 / ((N : ℝ) + 1))).measurable t
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite f
  have hFm : Measurable fun σ : Fin 2 → SmartPathState N M => f fun r => (σ r).1 :=
    measurable_spin_only f
  have hexp1 := integral_replicaPairAverage_tilted_eq_combination
    (μ := smartPathBase N M) (P := smartPathDisorder Pold v) hE hprob hFm
    (fun σ => hC _) (U := fun ω => pairTripleKernel w t ω k₀ k₁ k₂)
    (measurable_pairTripleKernel_joint hu.measurable_partial t k₀ k₁ k₂)
    (fun ω a b => abs_pairTripleKernel_le hu.abs_partial_le t ω k₀ k₁ k₂ a b)
  have hexp2 := integral_replicaPairAverage_tilted_eq_combination
    (μ := smartPathBase N M) (P := smartPathDisorder Pold v) hE hprob hFm
    (fun σ => hC _) (U := fun _ => lastSpinKernel)
    (measurable_lastSpinKernel.comp measurable_snd)
    (fun _ a b => abs_lastSpinKernel_le a b)
  obtain ⟨comb, hcomb⟩ : ∃ comb : (Option (Option (Fin 2)) → Option (Option (Fin 2)) → ℝ) → ℝ,
      ∀ T', comb T' =
        (∑ p : Fin 2 × Fin 2 with p.1 < p.2, T' (some (some p.1)) (some (some p.2))) -
          (Fintype.card (Fin 2) : ℝ) * (∑ r : Fin 2, T' (some (some r)) (some none)) +
          (Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) + 1) / 2 *
            T' (some none) none := ⟨_, fun _ => rfl⟩
  obtain ⟨T1, hT1, e1⟩ : ∃ T1 : Option (Option (Fin 2)) → Option (Option (Fin 2)) → ℝ,
      (∀ i j, T1 i j = 𝔼ᴿ⟨f (fun r => (σ (some (some r))).1) *
          pairTripleKernel w t ω k₀ k₁ k₂ (σ i) (σ j)⟩[ω, σ; Option (Option (Fin 2)),
          pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t, smartPathDisorder Pold v]) ∧
      ∫ ω, replicaPairAverage ((smartPathBase N M).tilted
          (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω))
        (fun σ : Fin 2 → SmartPathState N M => f fun r => (σ r).1)
        (pairTripleKernel w t ω k₀ k₁ k₂) ∂smartPathDisorder Pold v = comb T1 :=
    ⟨_, fun _ _ => rfl, by rw [hcomb]; exact hexp1⟩
  obtain ⟨T2, hT2, e2⟩ : ∃ T2 : Option (Option (Fin 2)) → Option (Option (Fin 2)) → ℝ,
      (∀ i j, T2 i j = 𝔼ᴿ⟨f (fun r => (σ (some (some r))).1) * lastSpinKernel (σ i) (σ j)⟩[
          ω, σ; Option (Option (Fin 2)), pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
          smartPathDisorder Pold v]) ∧
      ∫ ω, replicaPairAverage ((smartPathBase N M).tilted
          (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω))
        (fun σ : Fin 2 → SmartPathState N M => f fun r => (σ r).1)
        lastSpinKernel ∂smartPathDisorder Pold v = comb T2 :=
    ⟨_, fun _ _ => rfl, by rw [hcomb]; exact hexp2⟩
  have hTT : ∀ i j, T i j = ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 * T1 i j - (v : ℝ) * T2 i j :=
    fun i j => by rw [hT i j, hT1, hT2]
  have hcombT : comb T = ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 * comb T1 - (v : ℝ) * comb T2 := by
    simp only [hcomb, hTT, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hderiv.deriv]
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu.abs_partial_le 0 0)
  have hcs := integral_integral_pi_tilted_abs_le_sqrt (μ := smartPathBase N M)
    (P := smartPathDisorder Pold v) hE hprob
    (G := fun _ σ => f fun r => (σ r).1) (hG := hFm.comp measurable_snd)
    (C := C) fun _ σ => hC _
  have hkey : 1 / ((N : ℝ) + 1) * ∑ k : Fin M, ∫ ω, replicaPairAverage ((smartPathBase N M).tilted
          (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω))
        (fun σ : Fin 2 → SmartPathState N M => f fun r => (σ r).1)
        (smartPathFieldKernel (pairFieldPartial (1 / ((N : ℝ) + 1)) w) t ω k)
          ∂(smartPathDisorder Pold v) -
      (v : ℝ) * ∫ ω, replicaPairAverage ((smartPathBase N M).tilted
          (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω))
        (fun σ : Fin 2 → SmartPathState N M => f fun r => (σ r).1) lastSpinKernel
          ∂(smartPathDisorder Pold v) - comb T =
      1 / ((N : ℝ) + 1) * ∑ k : Fin M, ∫ ω, replicaPairAverage ((smartPathBase N M).tilted
          (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω))
        (fun σ : Fin 2 → SmartPathState N M => f fun r => (σ r).1)
        (smartPathFieldKernel (pairFieldPartial (1 / ((N : ℝ) + 1)) w) t ω k)
          ∂(smartPathDisorder Pold v) -
      ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 * ∫ ω, replicaPairAverage ((smartPathBase N M).tilted
          (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω))
        (fun σ : Fin 2 → SmartPathState N M => f fun r => (σ r).1)
        (pairTripleKernel w t ω k₀ k₁ k₂) ∂(smartPathDisorder Pold v) := by
    rw [hcombT, e1, e2]
    ring
  rw [← hcomb T, hkey]
  refine h522.trans ?_
  exact mul_le_mul_of_nonneg_left hcs (by positivity)

/-- Real arithmetic of `exists_abs_pairTerm_le`: replace `α³ → a³` and `α r* → v` in (5.77). -/
theorem abs_pairTerm_arith {a α D v rs ρ C E X Y m s L1 L Kc : ℝ} (hD : 0 ≤ D) (hα : 0 ≤ α)
    (hαa : α ≤ a) (ham : a - α = 3 / m) (hm : 0 < m) (hs : 0 < s) (hsm : s ≤ m) (haD : a * D ≤ 1)
    (hr : |v - α * rs| ≤ ρ) (hρ : 0 ≤ ρ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hL1L : L1 ≤ L)
    (hL : 1 ≤ L) (h577 : |α ^ 3 * C - α * rs * E| ≤
      L1 * α ^ 2 * D * X * Y + Kc / s * X) (hC : |C| ≤ D ^ 2 * X) (hE : |E| ≤ X) :
    |a ^ 3 * C - v * E| ≤ L * a ^ 2 * D * X * Y + ((Kc + 9) / s + L * ρ) * X := by
  have ha0 : 0 ≤ a := hα.trans hαa
  have e : a ^ 3 * C - v * E =
      (α ^ 3 * C - α * rs * E) + (a ^ 3 - α ^ 3) * C + (α * rs - v) * E := by ring
  have hd0 : 0 ≤ a ^ 3 - α ^ 3 := sub_nonneg.2 (pow_le_pow_left₀ hα hαa 3)
  have hd : a ^ 3 - α ^ 3 ≤ 9 * a ^ 2 / m := by
    have h1 : a ^ 3 - α ^ 3 = (a - α) * (a ^ 2 + a * α + α ^ 2) := by ring
    have h2 : a ^ 2 + a * α + α ^ 2 ≤ 3 * a ^ 2 := by nlinarith
    rw [h1, ham]
    calc 3 / m * (a ^ 2 + a * α + α ^ 2) ≤ 3 / m * (3 * a ^ 2) := by gcongr
      _ = 9 * a ^ 2 / m := by ring
  have hDa : (a * D) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg ha0 hD) haD
  have h2 : |(a ^ 3 - α ^ 3) * C| ≤ 9 / s * X := by
    rw [abs_mul, abs_of_nonneg hd0]
    calc (a ^ 3 - α ^ 3) * |C| ≤ (9 * a ^ 2 / m) * (D ^ 2 * X) :=
          mul_le_mul hd hC (abs_nonneg _) (by positivity)
      _ = 9 / m * ((a * D) ^ 2) * X := by ring
      _ ≤ 9 / m * 1 * X := by gcongr
      _ ≤ 9 / s * X := by
          rw [mul_one]
          gcongr
  have h3 : |(α * rs - v) * E| ≤ ρ * X := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hr hE (abs_nonneg _) hρ
  have hρL : ρ * X ≤ L * ρ * X := by
    have : ρ ≤ L * ρ := le_mul_of_one_le_left hρ hL
    exact mul_le_mul_of_nonneg_right this hX
  have hLa : L1 * α ^ 2 * D * X * Y ≤ L * a ^ 2 * D * X * Y := by
    have h : α ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hα hαa 2
    have : 0 ≤ D * X * Y := by positivity
    calc L1 * α ^ 2 * D * X * Y = (L1 * α ^ 2) * (D * X * Y) := by ring
      _ ≤ (L * a ^ 2) * (D * X * Y) := by gcongr
      _ = _ := by ring
  rw [e]
  calc _ ≤ |α ^ 3 * C - α * rs * E| + |(a ^ 3 - α ^ 3) * C| + |(α * rs - v) * E| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (L1 * α ^ 2 * D * X * Y + Kc / s * X) + 9 / s * X + ρ * X := by gcongr
    _ ≤ _ := by
        have : (Kc + 9) / s * X = Kc / s * X + 9 / s * X := by ring
        nlinarith [hLa, hρL, this]

/-- **(5.77) transported to a pair term of (5.80).** Let `ρ' : R → ι` be an injection of the `R`
replicas of the observable `f` into the replicas `ι` of Proposition 5.5.2, `a = M/(N+1)` and
`α = m/(N+1)` with `m + 3 = M` (`m = |K|`, three constraints removed).  If the bound (5.77) holds
for the observable `F = f ∘ ρ'` and two replicas `i ≠ j` of `ι` (with `r*` any real number `rs`),
then the pair term `a³ C_{i,j} - v ν_t(f ε_i ε_j)` is at most
`L a² D ν_t(f²)^{1/2} Y + ((Kc + 9)/√(N+1) + L ρ) ν_t(f²)^{1/2}`, `ρ ≥ |v - α r*|`, `Y ≥ 0` the
overlap factor.  Proof: `a³ C - v E = (α³ C - α r* E) + (a³ - α³) C + (α r* - v) E`; `|C| ≤ D²
ν_t(|F|)`, `|E| ≤ ν_t(|F|)`, `ν_t(|F|) ≤ ν_t(F²)^{1/2}`
(`abs_integral_integral_pi_tilted_le_mul_sqrt`), the marginal identity
`ν_t(F²) = ν_t(f²)` (`integral_pi_comp_injective`) and `abs_pairTerm_arith`. -/
theorem abs_pairTerm_le_of_pairTripleKernel_le {ι R : Type*} [Fintype ι] [Fintype R]
    {ρ' : R → ι} (hρ' : Function.Injective ρ') {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) {N M m : ℕ} (hm : m + 3 = M) {k₀ k₁ k₂ : Fin M} (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold] {α ρ rs Y L₁ L Kc t : ℝ}
    (hα : α = (m : ℝ) / ((N : ℝ) + 1)) (hρ : 0 ≤ ρ) (haD : (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1)
    (hr : |(v : ℝ) - α * rs| ≤ ρ) (hY : 0 ≤ Y) (hL₁L : L₁ ≤ L) (hL : 1 ≤ L)
    (f : (R → PerceptronSpin N) → ℝ) (i j : ι)
    (h577 : |α ^ 3 * 𝔼ᴿ⟨f (fun r => (σ (ρ' r)).1) *
            pairTripleKernel w t ω k₀ k₁ k₂ (σ i) (σ j)⟩[ω, σ; ι,
            pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t, smartPathDisorder Pold v] -
        α * rs * 𝔼ᴿ⟨((((σ i).1.2 : ℤ) : ℝ) * (((σ j).1.2 : ℤ) : ℝ)) *
            f (fun r => (σ (ρ' r)).1)⟩[ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
            smartPathDisorder Pold v]| ≤
      L₁ * α ^ 2 * D *
          √(𝔼ᴿ⟨f (fun r => (σ (ρ' r)).1) ^ 2⟩[ω, σ; ι,
            pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t, smartPathDisorder Pold v]) * Y +
        Kc / √((N : ℝ) + 1) *
          √(𝔼ᴿ⟨f (fun r => (σ (ρ' r)).1) ^ 2⟩[ω, σ; ι,
            pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t, smartPathDisorder Pold v])) :
    |((M : ℝ) / ((N : ℝ) + 1)) ^ 3 *
          𝔼ᴿ⟨f (fun r => (σ (ρ' r)).1) *
            pairTripleKernel w t ω k₀ k₁ k₂ (σ i) (σ j)⟩[ω, σ; ι,
            pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t, smartPathDisorder Pold v] -
        (v : ℝ) * 𝔼ᴿ⟨f (fun r => (σ (ρ' r)).1) * lastSpinKernel (σ i) (σ j)⟩[ω, σ; ι,
            pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t, smartPathDisorder Pold v]| ≤
      L * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 * D *
          √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; R, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
            smartPathDisorder Pold v]) * Y +
        ((Kc + 9) / √((N : ℝ) + 1) + L * ρ) *
          √(𝔼ᴿ⟨f (fun r => (σ r).1) ^ 2⟩[ω, σ; R, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
            smartPathDisorder Pold v]) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu.abs_partial_le 0 0)
  have hm0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hPd : IsProbabilityMeasure (smartPathDisorder Pold v) := by
    rw [smartPathDisorder_eq]; infer_instance
  have hprob (ω : SmartPathDisorder N M) : IsProbabilityMeasure ((smartPathBase N M).tilted
      (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω)) :=
    isProbabilityMeasure_tilted_smartPathFieldEnergy
      (hu.toField (M := M) (1 / ((N : ℝ) + 1))).measurable (hu.toField _).le ω t
  have hE := measurable_smartPathFieldEnergy (N := N)
    (hu.toField (M := M) (1 / ((N : ℝ) + 1))).measurable t
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite f
  have hFι : Measurable fun σ : ι → SmartPathState N M => f fun r => (σ (ρ' r)).1 :=
    measurable_spin_only (fun s : ι → PerceptronSpin N => f fun r => s (ρ' r))
  have hFR : Measurable fun σ : R → SmartPathState N M => f fun r => (σ r).1 :=
    measurable_spin_only f
  -- the marginal identity
  have hmarg : ∫ ω, ∫ σ : ι → SmartPathState N M, (f fun r => (σ (ρ' r)).1) ^ 2
        ∂(Measure.pi fun _ : ι => (smartPathBase N M).tilted
          (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω))
        ∂smartPathDisorder Pold v =
      ∫ ω, ∫ σ : R → SmartPathState N M, (f fun r => (σ r).1) ^ 2
        ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted
          (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω))
        ∂smartPathDisorder Pold v :=
    integral_congr_ae (ae_of_all _ fun ω => by
      have := hprob ω
      exact integral_pi_comp_injective ((smartPathBase N M).tilted
        (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω)) hρ'
        (fun τ : R → SmartPathState N M => (f fun r => (τ r).1) ^ 2)
        (hFR.pow_const 2).aestronglyMeasurable)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = √(∫ ω, ∫ σ : R → SmartPathState N M, (f fun r => (σ r).1) ^ 2
        ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted
          (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω))
        ∂smartPathDisorder Pold v) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; exact Real.sqrt_nonneg _
  have hΦm : Measurable fun p : SmartPathDisorder N M × (ι → SmartPathState N M) =>
      f fun r => (p.2 (ρ' r)).1 := hFι.comp measurable_snd
  have hCb := abs_integral_integral_pi_tilted_le_mul_sqrt (μ := smartPathBase N M)
    (P := smartPathDisorder Pold v) hE hprob
    (G := fun ω σ => (f fun r => (σ (ρ' r)).1) * pairTripleKernel w t ω k₀ k₁ k₂ (σ i) (σ j))
    (Φ := fun _ σ => f fun r => (σ (ρ' r)).1) hΦm (C := C) (fun _ σ => hC _)
    (B := D ^ 2) (sq_nonneg D) fun ω σ => by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_pairTripleKernel_le hu.abs_partial_le t ω k₀ k₁ k₂ _ _)
        (abs_nonneg _)
  have hEb := abs_integral_integral_pi_tilted_le_mul_sqrt (μ := smartPathBase N M)
    (P := smartPathDisorder Pold v) hE hprob
    (G := fun _ σ => (f fun r => (σ (ρ' r)).1) * lastSpinKernel (σ i) (σ j))
    (Φ := fun _ σ => f fun r => (σ (ρ' r)).1) hΦm (C := C) (fun _ σ => hC _)
    (B := 1) zero_le_one fun ω σ => by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_lastSpinKernel_le _ _) (abs_nonneg _)
  rw [hmarg, ← hX] at hCb hEb
  rw [hmarg, ← hX] at h577
  have hEE : 𝔼ᴿ⟨((((σ i).1.2 : ℤ) : ℝ) * (((σ j).1.2 : ℤ) : ℝ)) *
        f (fun r => (σ (ρ' r)).1)⟩[ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
        smartPathDisorder Pold v] =
      𝔼ᴿ⟨f (fun r => (σ (ρ' r)).1) * lastSpinKernel (σ i) (σ j)⟩[
        ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t, smartPathDisorder Pold v] :=
    integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun σ => by
      simp only [lastSpinKernel_eq]; ring))
  rw [hEE] at h577
  rw [← hX]
  have hsm : √((N : ℝ) + 1) ≤ (N : ℝ) + 1 := by
    refine Real.sqrt_le_iff.2 ⟨hm0.le, ?_⟩
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hMm : (M : ℝ) = m + 3 := by rw [← hm]; push_cast; ring
  refine abs_pairTerm_arith hD (by rw [hα]; positivity) ?_ ?_ hm0 (Real.sqrt_pos.2 hm0) hsm haD
    hr hρ hX0 hY hL₁L hL h577 (by simpa using hCb) (by simpa using hEb)
  · rw [hα, hMm]
    exact div_le_div_of_nonneg_right (by linarith) hm0.le
  · rw [hα, hMm]
    field_simp
    ring

end SpinGlasses
