/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyFieldMoment
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointSymmetry
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointContinuity
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.QuenchedTilted

/-!
# Section 5.5: the three-site perturbation of the cavity energy (5.102)

To compare the Gibbs measure of the pair energy `V = pairFieldEnergy c u` on `m + 3` sites with the
product measure in which three chosen sites are decoupled, the three sites are split off. Their
interaction with the remaining `m` sites differs from the fixed-point field `ψ` (the book's
`γ`, at density `c (m + 3)`) by a quantity whose mean square for the Gibbs law of the old sites is
`O(c D)`. This is (5.98) at density `c m`, the shift of the density from `c m` to `c (m + 3)`,
and the bounded energy among the three sites.

## Main declarations

* `SpinGlasses.sq_add_add_add_le`: the elementary mean-square inequality for the decomposition.
* `SpinGlasses.abs_pairFieldEnergy_three_le`: the energy of three sites is at most `9 c D / 2`.
* `SpinGlasses.abs_pairDelta_le`: the uniform bound on the perturbation of the cavity energy.
* `SpinGlasses.integral_integral_pairDelta_sq_le`: its quenched second moment is at most
  `1200 c D` for every position of the three sites.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset

namespace SpinGlasses

/-- The sum of three bounded errors and a bounded energy has a mean square bounded termwise. -/
theorem sq_add_add_add_le {t₀ t₁ t₂ ε₀ ε₁ ε₂ e κ : ℝ} (h₀ : |ε₀| ≤ 6 * κ) (h₁ : |ε₁| ≤ 6 * κ)
    (h₂ : |ε₂| ≤ 6 * κ) (he : |e| ≤ 9 / 2 * κ) :
    ((t₀ + ε₀) + (t₁ + ε₁) + (t₂ + ε₂) + e) ^ 2 ≤ 8 * (t₀ ^ 2 + t₁ ^ 2 + t₂ ^ 2) + 945 * κ ^ 2 := by
  have h4 (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 4))) (f := ![a, b, c, d])
    simpa [Fin.sum_univ_four, add_assoc] using this
  have h2 (t ε : ℝ) (h : |ε| ≤ 6 * κ) : (t + ε) ^ 2 ≤ 2 * t ^ 2 + 72 * κ ^ 2 := by
    have : ε ^ 2 ≤ (6 * κ) ^ 2 := sq_le_sq' (by linarith [abs_le.1 h]) (abs_le.1 h).2
    nlinarith [sq_nonneg (t - ε)]
  have he2 : e ^ 2 ≤ (9 / 2 * κ) ^ 2 := sq_le_sq' (by linarith [abs_le.1 he]) (abs_le.1 he).2
  nlinarith [h4 (t₀ + ε₀) (t₁ + ε₁) (t₂ + ε₂) e, h2 t₀ ε₀ h₀, h2 t₁ ε₁ h₁, h2 t₂ ε₂ h₂]

/-- The energy among three sites is at most `9 c D / 2`. -/
theorem abs_pairFieldEnergy_three_le {u : ℝ → ℝ → ℝ} {D c : ℝ} (hu : ∀ x y, |u x y| ≤ D)
    (hc0 : 0 ≤ c) (y : Fin 3 → ℝ) : |pairFieldEnergy c u y| ≤ 9 / 2 * (c * D) := by
  have := abs_pairFieldSum_le (c := c) hu (univ : Finset (Fin 3)) y
  simp only [card_univ, Fintype.card_fin] at this
  rw [abs_of_nonneg hc0] at this
  refine le_trans (by simpa only [pairFieldEnergy_def] using this) (le_of_eq ?_)
  push_cast; ring

/-- **A uniform bound on the perturbation of the cavity energy by three sites.** -/
theorem abs_pairDelta_le {u : ℝ → ℝ → ℝ} {D c : ℝ} (hu : ∀ x y, |u x y| ≤ D) (hc0 : 0 ≤ c)
    {m : ℕ} {ψ : ℝ → ℝ} (hψ1 : ∀ y, |ψ y| ≤ 1) (s : Fin m → ℝ) (y : Fin 3 → ℝ) :
    |c * ∑ i : Fin m, ∑ j : Fin 3, u (s i) (y j) - ∑ j, ψ (y j) + pairFieldEnergy c u y| ≤
      3 * (c * m * D) + 3 + 9 / 2 * (c * D) := by
  have h1 : |c * ∑ i : Fin m, ∑ j : Fin 3, u (s i) (y j)| ≤ 3 * (c * m * D) := by
    rw [abs_mul, abs_of_nonneg hc0]
    have h := Finset.abs_sum_le_card_mul_of_abs_le (fun i : Fin m => ∑ j : Fin 3, u (s i) (y j))
      (C := 3 * D) fun i => by
        simpa using Finset.abs_sum_le_card_mul_of_abs_le (fun j : Fin 3 => u (s i) (y j))
          (C := D) fun j => hu _ _
    simp only [Fintype.card_fin] at h
    calc c * |∑ i : Fin m, ∑ j : Fin 3, u (s i) (y j)| ≤ c * (m * (3 * D)) :=
          mul_le_mul_of_nonneg_left h hc0
      _ = 3 * (c * m * D) := by ring
  have h2 : |∑ j, ψ (y j)| ≤ 3 := by
    simpa using Finset.abs_sum_le_card_mul_of_abs_le (fun j : Fin 3 => ψ (y j)) (C := 1)
      fun j => hψ1 _
  have h3 := abs_pairFieldEnergy_three_le hu hc0 y
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)

/-- **The perturbation of the cavity energy by three sites, second moment (5.102).** For `m`
old sites with energy `E₁` and three removed sites at positions `y_j`, the interaction of the
removed sites with the old ones, minus the fixed-point field `ψ` at density `c (m + 3)`, plus the
energy among the removed sites, has mean square `O(c D)` for the Gibbs law of the old sites. -/
theorem integral_integral_pairDelta_sq_le {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (hsymm : ∀ x y, u x y = u y x) {N m : ℕ} {c : ℝ}
    (hc : c = 1 / ((N : ℝ) + 1)) {q : ℝ}
    (hsmall : 4 * Real.exp 4 * (c * ((m + 3 : ℕ) : ℝ)) * D ≤ 1) {ψ : ℝ → ℝ}
    (hψm : Measurable ψ)
    (hψ : ∀ y, ψ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (c * ((m + 3 : ℕ) : ℝ)) u ψ y)
    (y : Fin 3 → ℝ) :
    ∫ z, ∫ a, (c * ∑ i : Fin m, ∑ j : Fin 3, u (√q * z i + √(1 - q) * a i) (y j) -
        ∑ j, ψ (y j) + pairFieldEnergy c u y) ^ 2
      ∂((Measure.pi fun _ : Fin m => gaussianReal 0 1).tilted
        fun a => pairFieldEnergy c u (fun i => √q * z i + √(1 - q) * a i))
      ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) ≤ 1200 * (c * D) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu.abs_le 0 0)
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hum : Measurable (uncurry u) := hu.measurable_uncurry
  have huc : ∀ x, Continuous (u x) := hu.continuous_snd
  have hm3 : (m : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by push_cast; linarith
  have hcm : 4 * Real.exp 4 * (c * (m : ℝ)) * D ≤ 1 :=
    le_trans (by gcongr) hsmall
  have hcD : c * D ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 4 * Real.exp 4 := by
      have := Real.add_one_le_exp 4; linarith
    have h3 : (1 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by
      push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    calc c * D ≤ (4 * Real.exp 4) * (c * ((m + 3 : ℕ) : ℝ)) * D := by
          have : c * D * 1 ≤ c * D * (4 * Real.exp 4 * ((m + 3 : ℕ) : ℝ)) := by
            gcongr; nlinarith
          nlinarith [this]
      _ ≤ 1 := by nlinarith [hsmall]
  have hκ0 : 0 ≤ c * D := mul_nonneg hc0 hD
  -- the fixed point equation and the contraction condition give `|ψ| ≤ α D ≤ 1`
  have hαD : c * ((m + 3 : ℕ) : ℝ) * D ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 4 * Real.exp 4 := by
      have := Real.add_one_le_exp 4; linarith
    have h0 : 0 ≤ c * ((m + 3 : ℕ) : ℝ) * D := by positivity
    nlinarith
  have hψ1 (y : ℝ) : |ψ y| ≤ 1 := by
    rw [hψ y]
    exact (abs_tiltedFieldOperator_le (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (by positivity) hu.abs_le ψ y).trans hαD
  -- the fixed point at the density of the old sites, and its distance to `ψ`
  obtain ⟨hψmm, hψm1, hψmfix⟩ := fieldFixedPoint_spec hu.abs_le hu.measurable_fst huc
    (mul_nonneg hc0 (Nat.cast_nonneg m)) hcm q
  have hθ : Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := by fun_prop
  have hshift (x : ℝ) : |fieldFixedPoint u (c * (m : ℝ)) q x - ψ x| ≤ 6 * (c * D) := by
    have h := abs_sub_le_two_mul_of_tiltedFieldOperator_fixedPoint_density
      (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) hθ hu.abs_le hu.measurable_fst
      (mul_nonneg hc0 (Nat.cast_nonneg _)) hsmall hψm hψmm hψ1 hψm1 hψ hψmfix x
    rw [abs_sub_comm]
    refine h.trans_eq ?_
    have : |c * (m : ℝ) - c * ((m + 3 : ℕ) : ℝ)| = 3 * c := by
      rw [show c * (m : ℝ) - c * ((m + 3 : ℕ) : ℝ) = -(3 * c) by push_cast; ring, abs_neg,
        abs_of_nonneg (by positivity)]
    rw [this]; ring
  -- the second moment of the empirical field (5.98)
  have hsmall98 : 4 * Real.exp 4 * ((m : ℝ) / ((N : ℝ) + 1)) * D ≤ 1 := by
    have : (m : ℝ) / ((N : ℝ) + 1) = c * m := by rw [hc, one_div, div_eq_inv_mul]
    rwa [this]
  have h98 (x : ℝ) := integral_integral_sq_empiricalField_sub_fieldFixedPoint_le (N := N) (M := m)
    hum hu.abs_le huc hsymm q hsmall98 x
  simp only [← hc] at h98
  -- notation for the Gibbs energy of the old sites and the observables
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ, ∀ z a,
      E₁ z a = pairFieldEnergy c u (fun i => √q * z i + √(1 - q) * a i) := ⟨_, fun _ _ => rfl⟩
  have hθm : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) =>
      fun i : Fin m => √q * p.1 i + √(1 - q) * p.2 i := by fun_prop
  have hE₁m : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) => E₁ p.1 p.2 := by
    have h := (measurable_pairFieldSum hum c (univ : Finset (Fin m))
      measurable_pi_apply).comp hθm
    convert h using 1
    funext p
    exact hE₁ p.1 p.2
  have hE₁b : ∀ z a, |E₁ z a| ≤ |c| / 2 * (m : ℝ) ^ 2 * D := fun z a => by
    rw [hE₁]
    simpa only [pairFieldEnergy_def, card_univ, Fintype.card_fin] using
      abs_pairFieldSum_le (c := c) hu.abs_le (univ : Finset (Fin m))
        (fun i => √q * z i + √(1 - q) * a i)
  have hprob (z : Fin m → ℝ) :
      IsProbabilityMeasure ((Measure.pi fun _ : Fin m => gaussianReal 0 1).tilted (E₁ z)) :=
    isProbabilityMeasure_tilted_of_ae_le (C := |c| / 2 * (m : ℝ) ^ 2 * D)
      (hE₁m.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ fun a => (le_abs_self _).trans (hE₁b z a))
  -- the three observables
  obtain ⟨T, hT⟩ : ∃ T : Fin 3 → (Fin m → ℝ) → (Fin m → ℝ) → ℝ, ∀ j z a,
      T j z a = c * ∑ i : Fin m, u (√q * z i + √(1 - q) * a i) (y j) -
        fieldFixedPoint u (c * (m : ℝ)) q (y j) := ⟨_, fun _ _ _ => rfl⟩
  have hsum {n : ℕ} (s : Fin n → ℝ) (x : ℝ) : |c * ∑ k, u (s k) x| ≤ c * n * D := by
    rw [abs_mul, abs_of_nonneg hc0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using
      Finset.abs_sum_le_card_mul_of_abs_le (fun k => u (s k) x) (fun k => hu.abs_le (s k) x)) hc0
  have hTm (j : Fin 3) : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) => T j p.1 p.2 := by
    have : (fun p : (Fin m → ℝ) × (Fin m → ℝ) => T j p.1 p.2) = fun p =>
        c * ∑ i : Fin m, u (√q * p.1 i + √(1 - q) * p.2 i) (y j) -
          fieldFixedPoint u (c * (m : ℝ)) q (y j) := funext fun p => hT j p.1 p.2
    rw [this]
    exact ((Finset.measurable_sum _ fun i _ =>
      (hu.measurable_fst (y j)).comp (by fun_prop)).const_mul c).sub measurable_const
  have hTb (j : Fin 3) (z a : Fin m → ℝ) : |T j z a| ≤ c * m * D + 1 := by
    rw [hT]
    exact (abs_sub _ _).trans (add_le_add (hsum _ _) (hψm1 _))
  have hGm (j : Fin 3) : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) => 8 * T j p.1 p.2 ^ 2 :=
    ((hTm j).pow_const 2).const_mul 8
  have hGb (j : Fin 3) (z a : Fin m → ℝ) : |8 * T j z a ^ 2| ≤ 8 * (c * m * D + 1) ^ 2 := by
    rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hTb j z a) 2) (by norm_num)
  -- the perturbation
  obtain ⟨F, hF⟩ : ∃ F : (Fin m → ℝ) → (Fin m → ℝ) → ℝ, ∀ z a,
      F z a = (c * ∑ i : Fin m, ∑ j : Fin 3, u (√q * z i + √(1 - q) * a i) (y j) -
        ∑ j, ψ (y j) + pairFieldEnergy c u y) ^ 2 := ⟨_, fun _ _ => rfl⟩
  have hδeq (z a : Fin m → ℝ) : c * ∑ i : Fin m, ∑ j : Fin 3, u (√q * z i + √(1 - q) * a i) (y j) -
        ∑ j, ψ (y j) + pairFieldEnergy c u y =
      ((T 0 z a + (fieldFixedPoint u (c * (m : ℝ)) q (y 0) - ψ (y 0))) +
        (T 1 z a + (fieldFixedPoint u (c * (m : ℝ)) q (y 1) - ψ (y 1))) +
        (T 2 z a + (fieldFixedPoint u (c * (m : ℝ)) q (y 2) - ψ (y 2))) +
        pairFieldEnergy c u y) := by
    simp only [hT, Fin.sum_univ_three]
    simp only [Finset.sum_add_distrib, mul_add]
    ring
  have hFle (z a : Fin m → ℝ) : F z a ≤ ∑ j, 8 * T j z a ^ 2 + 945 * (c * D) ^ 2 := by
    rw [hF, hδeq, Fin.sum_univ_three]
    have he : |pairFieldEnergy c u y| ≤ 9 / 2 * (c * D) := by
      have := abs_pairFieldSum_le (c := c) hu.abs_le (univ : Finset (Fin 3)) y
      simp only [card_univ, Fintype.card_fin] at this
      rw [abs_of_nonneg hc0] at this
      refine (le_trans (by simpa only [pairFieldEnergy_def] using this) (le_of_eq ?_))
      push_cast; ring
    have := sq_add_add_add_le (t₀ := T 0 z a) (t₁ := T 1 z a) (t₂ := T 2 z a) (κ := c * D)
      (hshift (y 0)) (hshift (y 1)) (hshift (y 2)) he
    linarith
  -- the iterated Gibbs average
  have hF1 : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) => F p.1 p.2 := by
    have : (fun p : (Fin m → ℝ) × (Fin m → ℝ) => F p.1 p.2) = fun p =>
        (c * ∑ i : Fin m, ∑ j : Fin 3, u (√q * p.1 i + √(1 - q) * p.2 i) (y j) -
          ∑ j, ψ (y j) + pairFieldEnergy c u y) ^ 2 := funext fun p => hF p.1 p.2
    rw [this]
    exact (((Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (hu.measurable_fst (y j)).comp (by fun_prop)).const_mul c).sub measurable_const |>.add
      measurable_const).pow_const 2
  have hFb : ∀ z a, |F z a| ≤ (3 * (c * m * D) + 3 + 9 / 2 * (c * D)) ^ 2 := fun z a => by
    rw [hF, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_pairDelta_le hu.abs_le hc0 hψ1 (fun i => √q * z i + √(1 - q) * a i) y) 2
  have hG : ∀ z a, F z a ≤ ∑ j, 8 * T j z a ^ 2 + 945 * (c * D) ^ 2 := hFle
  have hmain := integral_integral_tilted_le_add (μ := Measure.pi fun _ : Fin m => gaussianReal 0 1)
    (E := E₁) hE₁m hprob (P := Measure.pi fun _ : Fin m => gaussianReal 0 1)
    (G := fun z a => ∑ j, 8 * T j z a ^ 2) hF1
    (Finset.measurable_sum _ fun j _ => hGm j) hFb (MG := 3 * (8 * (c * m * D + 1) ^ 2))
    (fun z a => (Finset.abs_sum_le_card_mul_of_abs_le (fun j => 8 * T j z a ^ 2)
      (fun j => hGb j z a)).trans_eq (by simp)) hG
  have hE₁fun : E₁ = fun z a => pairFieldEnergy c u (fun i => √q * z i + √(1 - q) * a i) :=
    funext fun z => funext fun a => hE₁ z a
  have h98' (j : Fin 3) : ∫ z, ∫ a, T j z a ^ 2
      ∂((Measure.pi fun _ : Fin m => gaussianReal 0 1).tilted (E₁ z))
      ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) ≤ 8 * (c * D) := by
    simp only [hT, hE₁fun]
    exact h98 (y j)
  have hΛ : ∫ z, ∫ a, ∑ j, 8 * T j z a ^ 2
      ∂((Measure.pi fun _ : Fin m => gaussianReal 0 1).tilted (E₁ z))
      ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) ≤ 192 * (c * D) := by
    rw [integral_integral_tilted_finset_sum (μ := Measure.pi fun _ : Fin m => gaussianReal 0 1)
      (E := E₁) univ hE₁m (fun j => hGm j) (fun j z a => hGb j z a)]
    calc _ ≤ ∑ _j : Fin 3, 8 * (8 * (c * D)) := Finset.sum_le_sum fun j _ => by
          simp_rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (h98' j) (by norm_num)
      _ = 192 * (c * D) := by simp; ring
  simp only [← hE₁, ← hF]
  calc _ ≤ 192 * (c * D) + 945 * (c * D) ^ 2 := hmain.trans (by linarith)
    _ ≤ 1200 * (c * D) := by nlinarith

end SpinGlasses
