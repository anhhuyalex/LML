/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.TripleSum
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyPairTriple
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyPairProduct
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityTriples
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceBase

/-!
# Section 5.5: the pair product estimate (5.102)

`|E⟨c³ ∑_{k₁} ∑_{k₂ ≠ k₁} ∑_{k₃ ≠ k₁} w(θ¹_{k₁}, θ¹_{k₂}) w(θ²_{k₁}, θ²_{k₃})⟩ - r(α, q)|`
`≤ K / √(N+1)`,
`r(α, q) = α r*`, `α = M/(N+1)`. The terms with `k₂ = k₃` are bounded by `D²` (there are
`M (M - 1)` of them, so they contribute `O(c)`), and the `M (M - 1) (M - 2)` terms with distinct
indices are each within `O(√c)` of `r* / α²` by `abs_integral_pairTriple_sub_le`.

## Main declarations

* `SpinGlasses.abs_pairProduct_numeric_le`,
  `SpinGlasses.abs_cube_mul_sum_sum_erase_sum_erase_sub_le`: the numerical and counting steps.
* `SpinGlasses.abs_integral_pairTriple_le`, `SpinGlasses.abs_integral_pairTriple_sub_le_of_ne`:
  one term of the triple sum.
* `SpinGlasses.abs_integral_decoupledPairProduct_sub_le`: the estimate for `m + 3` constraints.
* `SpinGlasses.abs_integral_decoupledPairProduct_sub_le_of_lt_three`: the estimate for `M < 3`.
* `SpinGlasses.exists_abs_pairProduct_sub_rAQ_le`: (5.102), with `c₀ = 4 e⁴`, for `D ≥ 1` and
  every `M`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped SpinGlasses.FieldEnergyNotation SpinGlasses.FreeEnergyNotation

namespace SpinGlasses

/-- The numerical comparison of `c³ M (M - 1) (M - 2) r / α²` with `α r`, `α = c M`. -/
theorem abs_pairProduct_numeric_le {c M r : ℝ} (hc : 0 < c) (hM : 3 ≤ M) (hr0 : 0 ≤ r)
    (hr : r ≤ 1) :
    |c ^ 3 * (M * (M - 1) * (M - 2)) * (r / (c * M) ^ 2) - c * M * r| ≤ 3 * c := by
  have hM0 : 0 < M := by linarith
  have e : c ^ 3 * (M * (M - 1) * (M - 2)) * (r / (c * M) ^ 2) - c * M * r =
      -(c * r * (3 * M - 2) / M) := by
    field_simp
    ring
  have h3 : 0 ≤ 3 * M - 2 := by linarith
  rw [e, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hM0]
  have : c * r * (3 * M - 2) ≤ c * 1 * (3 * M - 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hc.le) h3
  nlinarith

/-- **Counting estimate for (5.102).** If every term `f a b c'` with distinct indices is within
`B` of `r / α²` (`α = c M`) and all terms are bounded by `D²`, then
`|c³ ∑_a ∑_{b ≠ a} ∑_{c' ≠ a} f a b c' - α r| ≤ 8 B + 4 c`. -/
theorem abs_cube_mul_sum_sum_erase_sum_erase_sub_le {ι : Type*} [DecidableEq ι] [Fintype ι]
    (f : ι → ι → ι → ℝ) {c D B r : ℝ} (hc : 0 < c) (hM : 3 ≤ Fintype.card ι)
    (hα2 : c * (Fintype.card ι : ℝ) ≤ 2) (hαD : c * (Fintype.card ι : ℝ) * D ≤ 1)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hb : ∀ a b c', |f a b c'| ≤ D ^ 2)
    (hd : ∀ a b c', b ≠ a → c' ≠ a → c' ≠ b →
      |f a b c' - r / (c * (Fintype.card ι : ℝ)) ^ 2| ≤ B) :
    |c ^ 3 * ∑ a, ∑ b ∈ univ.erase a, ∑ c' ∈ univ.erase a, f a b c' -
      c * (Fintype.card ι : ℝ) * r| ≤ 8 * B + 4 * c := by
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (Fintype.card ι : ℝ) := ⟨_, rfl⟩
  have hM3 : (3 : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast hM
  rw [← hMdef] at hα2 hαD hd ⊢
  have h1 := Finset.abs_sum_sum_erase_sum_erase_sub_le (univ : Finset ι) f
    (r / (c * M) ^ 2) B fun a _ b hb' c' hc' => by
      simp only [mem_erase, mem_univ, and_true] at hb' hc'
      exact hd a b c' hb' hc'.2 hc'.1
  have hn : (((univ : Finset ι).card * ((univ : Finset ι).card - 1) *
      ((univ : Finset ι).card - 2) : ℕ) : ℝ) = M * (M - 1) * (M - 2) := by
    have h2 : 2 ≤ (univ : Finset ι).card := by rw [card_univ]; omega
    have h1' : 1 ≤ (univ : Finset ι).card := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2, Nat.cast_sub h1', card_univ, ← hMdef]
    norm_num
  rw [hn] at h1
  obtain ⟨S3, hS3⟩ : ∃ S3 : ℝ, S3 =
      ∑ a, ∑ b ∈ univ.erase a, ∑ c' ∈ univ.erase a, f a b c' := ⟨_, rfl⟩
  obtain ⟨Sr, hSr⟩ : ∃ Sr : ℝ, Sr = ∑ a, ∑ b ∈ univ.erase a, f a b b := ⟨_, rfl⟩
  rw [← hS3, ← hSr] at h1
  rw [← hS3]
  have hSrb : |Sr| ≤ M * (M - 1) * D ^ 2 := by
    rw [hSr]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ a ∈ (univ : Finset ι), |∑ b ∈ univ.erase a, f a b b| ≤ (M - 1) * D ^ 2 := by
      intro a _
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun b _ => hb a b b).trans ?_
      rw [sum_const, card_erase_of_mem (mem_univ a), card_univ, nsmul_eq_mul,
        Nat.cast_sub (by omega), ← hMdef]
      simp
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, ← hMdef]
    linarith
  have hnR := abs_pairProduct_numeric_le hc hM3 hr0 hr1
  have hc3 : 0 ≤ c ^ 3 := by positivity
  have hn0 : 0 ≤ M * (M - 1) * (M - 2) := by
    have : 0 ≤ M - 1 := by linarith
    have : 0 ≤ M - 2 := by linarith
    positivity
  -- decomposition
  have e : c ^ 3 * S3 - c * M * r =
      c ^ 3 * (S3 - Sr - M * (M - 1) * (M - 2) * (r / (c * M) ^ 2)) + c ^ 3 * Sr +
        (c ^ 3 * (M * (M - 1) * (M - 2)) * (r / (c * M) ^ 2) - c * M * r) := by ring
  have t1 : |c ^ 3 * (S3 - Sr - M * (M - 1) * (M - 2) * (r / (c * M) ^ 2))| ≤
      c ^ 3 * (M * (M - 1) * (M - 2)) * B := by
    have := mul_le_mul_of_nonneg_left h1 hc3
    rw [abs_mul, abs_of_nonneg hc3]
    linarith
  have t2 : |c ^ 3 * Sr| ≤ c := by
    rw [abs_mul, abs_of_nonneg hc3]
    have h0 : 0 ≤ c * M * D := by positivity
    have : c ^ 3 * (M * (M - 1) * D ^ 2) ≤ c * (c * M * D) ^ 2 := by
      have : M * (M - 1) ≤ M ^ 2 := by nlinarith
      calc c ^ 3 * (M * (M - 1) * D ^ 2) ≤ c ^ 3 * (M ^ 2 * D ^ 2) := by
            gcongr
        _ = c * (c * M * D) ^ 2 := by ring
    calc c ^ 3 * |Sr| ≤ c ^ 3 * (M * (M - 1) * D ^ 2) := mul_le_mul_of_nonneg_left hSrb hc3
      _ ≤ c * (c * M * D) ^ 2 := this
      _ ≤ c * 1 := by
          gcongr
          nlinarith
      _ = c := mul_one c
  have t4 : c ^ 3 * (M * (M - 1) * (M - 2)) * B ≤ 8 * B := by
    have h0 : 0 ≤ c * M := by positivity
    have : c ^ 3 * (M * (M - 1) * (M - 2)) ≤ (c * M) ^ 3 := by
      have : M * (M - 1) * (M - 2) ≤ M ^ 3 := by nlinarith
      calc c ^ 3 * (M * (M - 1) * (M - 2)) ≤ c ^ 3 * M ^ 3 := by gcongr
        _ = (c * M) ^ 3 := by ring
    have h8 : (c * M) ^ 3 ≤ 8 := by
      calc (c * M) ^ 3 ≤ 2 ^ 3 := by gcongr
        _ = 8 := by norm_num
    exact mul_le_mul_of_nonneg_right (this.trans h8) hB
  rw [e]
  calc _ ≤ |c ^ 3 * (S3 - Sr - M * (M - 1) * (M - 2) * (r / (c * M) ^ 2)) + c ^ 3 * Sr| +
        |c ^ 3 * (M * (M - 1) * (M - 2)) * (r / (c * M) ^ 2) - c * M * r| := abs_add_le _ _
    _ ≤ (|c ^ 3 * (S3 - Sr - M * (M - 1) * (M - 2) * (r / (c * M) ^ 2))| + |c ^ 3 * Sr|) +
        |c ^ 3 * (M * (M - 1) * (M - 2)) * (r / (c * M) ^ 2) - c * M * r| := by
          gcongr; exact abs_add_le _ _
    _ ≤ 8 * B + 4 * c := by linarith

/-- Every term of the triple sum is bounded by `D²`. -/
theorem abs_integral_pairTriple_le {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D)
    {n : ℕ} (c q : ℝ) (a b b' : Fin n) :
    |∫ z : Fin n → ℝ, ∫ τ : Fin 2 → Fin n → ℝ,
        w (√q * z a + √(1 - q) * τ 0 a) (√q * z b + √(1 - q) * τ 0 b) *
          w (√q * z a + √(1 - q) * τ 1 a) (√q * z b' + √(1 - q) * τ 1 b')
      ∂(Measure.pi fun _ : Fin 2 => (Measure.pi fun _ : Fin n => gaussianReal 0 1).tilted
        fun ξ => pairFieldEnergy c u (fun k => √q * z k + √(1 - q) * ξ k))
      ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)| ≤ D ^ 2 :=
  abs_integral_integral_pi_tilted_le (Ω := Fin n → ℝ) (α := Fin n → ℝ) (ι := Fin 2)
    (μ := Measure.pi fun _ : Fin n => gaussianReal 0 1)
    (P := Measure.pi fun _ : Fin n => gaussianReal 0 1)
    (E := fun z ξ => pairFieldEnergy c u (fun k => √q * z k + √(1 - q) * ξ k))
    (G := fun z τ => w (√q * z a + √(1 - q) * τ 0 a) (√q * z b + √(1 - q) * τ 0 b) *
      w (√q * z a + √(1 - q) * τ 1 a) (√q * z b' + √(1 - q) * τ 1 b')) (C := D ^ 2)
    (isProbabilityMeasure_tilted_pairFieldEnergy hu c q)
    fun _ _ => abs_mul_le_sq_of_abs_le (hu.abs_partial_le _ _) (hu.abs_partial_le _ _)

/-- A term of the triple sum with three distinct indices is within `K √c` of `r* / α²`, by
`abs_integral_pairTriple_sub_le` and the relabelling `exists_perm_triple`. -/
theorem abs_integral_pairTriple_sub_le_of_ne {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (hsymm : ∀ x y, u x y = u y x) {N m : ℕ} {c : ℝ}
    (hc : c = 1 / ((N : ℝ) + 1)) {q : ℝ}
    (hsmall : 4 * Real.exp 4 * (c * ((m + 3 : ℕ) : ℝ)) * D ≤ 1) {a b b' : Fin (m + 3)}
    (hba : b ≠ a) (hb'a : b' ≠ a) (hb'b : b' ≠ b) :
    |(∫ z : Fin (m + 3) → ℝ, ∫ τ : Fin 2 → Fin (m + 3) → ℝ,
        w (√q * z a + √(1 - q) * τ 0 a) (√q * z b + √(1 - q) * τ 0 b) *
          w (√q * z a + √(1 - q) * τ 1 a) (√q * z b' + √(1 - q) * τ 1 b')
      ∂(Measure.pi fun _ : Fin 2 => (Measure.pi fun _ : Fin (m + 3) => gaussianReal 0 1).tilted
        fun ξ => pairFieldEnergy c u (fun k => √q * z k + √(1 - q) * ξ k))
      ∂(Measure.pi fun _ : Fin (m + 3) => gaussianReal 0 1)) -
      rStar[q, fieldFixedPoint u (c * ((m + 3 : ℕ) : ℝ)) q] / (c * ((m + 3 : ℕ) : ℝ)) ^ 2| ≤
      Real.exp 44 * (D ^ 4 + 4800 * D) * √c := by
  have h01 : Fin.natAdd m (0 : Fin 3) ≠ Fin.natAdd m 1 := by simp [Fin.ext_iff]
  have h02 : Fin.natAdd m (0 : Fin 3) ≠ Fin.natAdd m 2 := by simp [Fin.ext_iff]
  have h12 : Fin.natAdd m (1 : Fin 3) ≠ Fin.natAdd m 2 := by simp [Fin.ext_iff]
  obtain ⟨π, h0, h1, h2⟩ := exists_perm_triple h01 h02 h12 hba.symm hb'a.symm hb'b.symm
  have key := abs_integral_pairTriple_sub_le hu hsymm hc (q := q) hsmall
    (finSumFinEquiv.trans π)
  have e0 : (finSumFinEquiv.trans π) (Sum.inr 0) = a := by
    simpa [finSumFinEquiv_apply_right] using h0
  have e1 : (finSumFinEquiv.trans π) (Sum.inr 1) = b := by
    simpa [finSumFinEquiv_apply_right] using h1
  have e2 : (finSumFinEquiv.trans π) (Sum.inr 2) = b' := by
    simpa [finSumFinEquiv_apply_right] using h2
  rw [e0, e1, e2] at key
  exact key

/-- **(5.102) for `m + 3` constraints.** The two-replica average of the pair product is within
`K √c` of `r(α, q) = α r*`, where `α = M/(N+1)` and `c = 1/(N+1)`. -/
theorem abs_integral_decoupledPairProduct_sub_le {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (hsymm : ∀ x y, u x y = u y x) {N m : ℕ} {c : ℝ}
    (hc : c = 1 / ((N : ℝ) + 1)) (q : ℝ)
    (hsmall : 4 * Real.exp 4 * (c * ((m + 3 : ℕ) : ℝ)) * D ≤ 1) (hD1 : 1 ≤ D) :
    |(𝔼ξ₂⟨decoupledPairProduct N (m + 3) w q z τ⟩[z, τ : Fin (m + 3);
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q]) -
      c * ((m + 3 : ℕ) : ℝ) * rStar[q, fieldFixedPoint u (c * ((m + 3 : ℕ) : ℝ)) q]| ≤
      (8 * (Real.exp 44 * (D ^ 4 + 4800 * D)) + 4) * √c := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu.abs_le 0 0)
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hum : Measurable (uncurry u) := hu.measurable_uncurry
  have humx : ∀ x, Measurable (u · x) := fun x => hum.comp (measurable_id.prodMk measurable_const)
  have huc : ∀ x, Continuous (u x) := hu.continuous_snd
  have hα : 0 < c * ((m + 3 : ℕ) : ℝ) := by positivity
  obtain ⟨hψm, hψ1, hψfix⟩ := fieldFixedPoint_spec hu.abs_le humx huc hα.le hsmall q
  have hα2 : c * ((m + 3 : ℕ) : ℝ) ≤ 2 :=
    le_two_of_mul_mul_le_one two_le_four_mul_exp_four hα.le hD1 (by rwa [mul_assoc] at hsmall)
  have hαD : c * ((m + 3 : ℕ) : ℝ) * D ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 4 * Real.exp 4 := by
      have := Real.add_one_le_exp 4
      linarith
    have : 0 ≤ c * ((m + 3 : ℕ) : ℝ) * D := by positivity
    nlinarith
  have hr0 := rStar_nonneg q (fieldFixedPoint u (c * ((m + 3 : ℕ) : ℝ)) q)
  have hr1 := rStar_le hu hα.le hψm hψfix
  have hr2 : rStar[q, fieldFixedPoint u (c * ((m + 3 : ℕ) : ℝ)) q] ≤ 1 :=
    hr1.trans (pow_le_one₀ (by positivity) hαD)
  rw [integral_integral_decoupledPairProduct_eq_sum hu, ← hc]
  have key := abs_cube_mul_sum_sum_erase_sum_erase_sub_le (ι := Fin (m + 3))
    (fun a b b' => ∫ z : Fin (m + 3) → ℝ, ∫ τ : Fin 2 → Fin (m + 3) → ℝ,
        w (√q * z a + √(1 - q) * τ 0 a) (√q * z b + √(1 - q) * τ 0 b) *
          w (√q * z a + √(1 - q) * τ 1 a) (√q * z b' + √(1 - q) * τ 1 b')
      ∂(Measure.pi fun _ : Fin 2 => (Measure.pi fun _ : Fin (m + 3) => gaussianReal 0 1).tilted
        fun ξ => pairFieldEnergy c u (fun k => √q * z k + √(1 - q) * ξ k))
      ∂(Measure.pi fun _ : Fin (m + 3) => gaussianReal 0 1)) hc0 (by simp)
    (by simpa using hα2) (by simpa using hαD) hD
    (B := Real.exp 44 * (D ^ 4 + 4800 * D) * √c) (by positivity) hr0 hr2
    (fun a b b' => abs_integral_pairTriple_le hu c q a b b')
    (fun a b b' hba hb'a hb'b => by
      simpa using abs_integral_pairTriple_sub_le_of_ne hu hsymm hc (q := q) hsmall hba hb'a hb'b)
  simp only [Fintype.card_fin] at key
  have hsq : c ≤ √c := Real.le_sqrt_of_sq_le (by nlinarith)
  refine key.trans ?_
  nlinarith [hsq]

/-- **(5.102) for at most two constraints.** For `M ≤ 2` the pair product has at most
`M (M-1)^2 ≤ 2` terms, each bounded by `D²`, and `r(α, q) ≤ α ≤ 2c`, so both sides are `O(c)`. -/
theorem abs_integral_decoupledPairProduct_sub_le_of_lt_three {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) {N M : ℕ} {c : ℝ} (hc : c = 1 / ((N : ℝ) + 1)) (q : ℝ)
    (hM : M < 3) (hsmall : 4 * Real.exp 4 * (c * (M : ℝ)) * D ≤ 1) :
    |(𝔼ξ₂⟨decoupledPairProduct N M w q z τ⟩[z, τ : Fin M;
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q]) -
      c * (M : ℝ) * rStar[q, fieldFixedPoint u (c * (M : ℝ)) q]| ≤ 4 * c := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu.abs_le 0 0)
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hum : Measurable (uncurry u) := hu.measurable_uncurry
  have humx : ∀ x, Measurable (u · x) := fun x => hum.comp (measurable_id.prodMk measurable_const)
  have huc : ∀ x, Continuous (u x) := hu.continuous_snd
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hM2 : (M : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 hM
  have hα : 0 ≤ c * (M : ℝ) := by positivity
  obtain ⟨hψm, -, hψfix⟩ := fieldFixedPoint_spec hu.abs_le humx huc hα hsmall q
  have hαD : c * (M : ℝ) * D ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 4 * Real.exp 4 := by
      have := Real.add_one_le_exp 4
      linarith
    have : 0 ≤ c * (M : ℝ) * D := by positivity
    nlinarith
  have hr0 := rStar_nonneg q (fieldFixedPoint u (c * (M : ℝ)) q)
  have hr2 : rStar[q, fieldFixedPoint u (c * (M : ℝ)) q] ≤ 1 :=
    (rStar_le hu hα hψm hψfix).trans (pow_le_one₀ (by positivity) hαD)
  have hrA : |c * (M : ℝ) * rStar[q, fieldFixedPoint u (c * (M : ℝ)) q]| ≤ 2 * c := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hr2 hα]
  rw [integral_integral_decoupledPairProduct_eq_sum hu, ← hc]
  have hE : |c ^ 3 * ∑ k₁ : Fin M, ∑ k₂ ∈ Finset.univ.erase k₁, ∑ k₃ ∈ Finset.univ.erase k₁,
      ∫ z : Fin M → ℝ, ∫ τ : Fin 2 → Fin M → ℝ,
        w (√q * z k₁ + √(1 - q) * τ 0 k₁) (√q * z k₂ + √(1 - q) * τ 0 k₂) *
          w (√q * z k₁ + √(1 - q) * τ 1 k₁) (√q * z k₃ + √(1 - q) * τ 1 k₃)
        ∂(Measure.pi fun _ : Fin 2 => (Measure.pi fun _ : Fin M => gaussianReal 0 1).tilted
          fun ξ => pairFieldEnergy c u (fun k => √q * z k + √(1 - q) * ξ k))
        ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)| ≤ 2 * c := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hS := Finset.abs_sum_sum_erase_sum_erase_le (Finset.univ : Finset (Fin M))
      (fun a b b' => ∫ z : Fin M → ℝ, ∫ τ : Fin 2 → Fin M → ℝ,
        w (√q * z a + √(1 - q) * τ 0 a) (√q * z b + √(1 - q) * τ 0 b) *
          w (√q * z a + √(1 - q) * τ 1 a) (√q * z b' + √(1 - q) * τ 1 b')
        ∂(Measure.pi fun _ : Fin 2 => (Measure.pi fun _ : Fin M => gaussianReal 0 1).tilted
          fun ξ => pairFieldEnergy c u (fun k => √q * z k + √(1 - q) * ξ k))
        ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)) (C := D ^ 2)
      fun a b b' => abs_integral_pairTriple_le hu c q a b b'
    simp only [Finset.card_univ, Fintype.card_fin] at hS
    refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_
    interval_cases M
    · simp [hc0.le]
    · simp [hc0.le]
    · have hs2 : 4 * Real.exp 4 * (c * 2) * D ≤ 1 := by simpa using hsmall
      have h1 : (1 : ℝ) ≤ 4 * Real.exp 4 := by
        have := Real.add_one_le_exp 4
        linarith
      have hcD : c * D ≤ 1 := by nlinarith [mul_nonneg hc0.le hD]
      have h3 : c * (c * D) ^ 2 ≤ c := by
        nlinarith [pow_le_one₀ (n := 2) (mul_nonneg hc0.le hD) hcD]
      norm_num
      nlinarith [h3]
  calc _ ≤ _ := abs_sub _ _
    _ ≤ 2 * c + 2 * c := add_le_add hE hrA
    _ = 4 * c := by ring

/-- **(5.102).** Under the book's standing hypothesis `D ≥ 1`, for `α = M / (N + 1)` with
`4 e⁴ α D ≤ 1`, the two-replica average of the pair product is within `K / √(N+1)` of
`r(α, q) = α r*(q, γ_{α,q})`, uniformly in `N`, `M` and `q ∈ [0, 1]`. The condition `D ≥ 1`
gives `α ≤ 2` and in particular `α³ ≤ 8`, which bounds the number of terms with distinct indices;
the symmetry of `u` is used to compare the energy of the three removed sites with the rest. For
`M < 3` the pair product and `r` are both `O(c)` (`..._of_lt_three`). -/
theorem exists_abs_pairProduct_sub_rAQ_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → 1 ≤ D →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α : ℝ}, α = M / ((N : ℝ) + 1) →
      c₀ * (α * D) ≤ 1 → ∀ {q : ℝ}, q ∈ Set.Icc (0 : ℝ) 1 →
      |𝔼ξ₂⟨decoupledPairProduct N M w q z τ⟩[z, τ : Fin M;
            pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q] - rAQ[u, α, q]| ≤
        Kc / √((N : ℝ) + 1) := by
  refine ⟨4 * Real.exp 4, by positivity, fun {u w w₁ w₂ w₁₁ w₁₂ w₂₂ D} hu hsymm hD1 => ?_⟩
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu.toPairPotential.abs_le 0 0)
  refine ⟨8 * (Real.exp 44 * (D ^ 4 + 4800 * D)) + 4, by positivity,
    fun {N M α} hα hc {q} _ => ?_⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  have hαc : α = c * (M : ℝ) := by rw [hα, hcdef]; ring
  have hc0 : 0 < c := by rw [hcdef]; positivity
  have hc1 : c ≤ 1 := by
    rw [hcdef, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hs : √c = 1 / √((N : ℝ) + 1) := by rw [hcdef, Real.sqrt_div' _ (by positivity)]; simp
  have hsq : c ≤ √c := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsmall : 4 * Real.exp 4 * (c * (M : ℝ)) * D ≤ 1 := by rw [← hαc, mul_assoc]; exact hc
  subst hαc
  have hK : ∀ K : ℝ, K / √((N : ℝ) + 1) = K * √c := fun K => by rw [hs]; ring
  rw [hK]
  rcases lt_or_ge M 3 with hM | hM
  · have h := abs_integral_decoupledPairProduct_sub_le_of_lt_three hu.toPairPotential hcdef q hM
      hsmall
    have hK0 : 0 ≤ 8 * (Real.exp 44 * (D ^ 4 + 4800 * D)) := by positivity
    calc _ ≤ 4 * c := h
      _ ≤ 4 * √c := by linarith
      _ ≤ (8 * (Real.exp 44 * (D ^ 4 + 4800 * D)) + 4) * √c := by
          nlinarith [Real.sqrt_nonneg c]
  · obtain ⟨m, rfl⟩ : ∃ m, M = m + 3 := ⟨M - 3, by omega⟩
    exact abs_integral_decoupledPairProduct_sub_le hu.toPairPotential hsymm hcdef q hsmall hD1

end SpinGlasses
