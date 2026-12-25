/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Moments of a sum of i.i.d. variables: the recurrence in the number of summands

Let `ν` be a probability measure on a measurable space `Ω` and `f : Ω → 𝕜` (valued in `ℝ`, `ℂ`
or any `RCLike` field) with all powers `f^j` `ν`-integrable.
For the product measure `ν^{⊗n}` on `Fin n → Ω` put `S_n(y) = ∑ᵢ f (yᵢ)`.
Splitting off the first coordinate (`measurePreserving_piFinSuccAbove`) gives

`𝔼 S_{n+1}^k = ∑_{j ≤ k} C(k, j) (∫ f^j dν) 𝔼 S_n^{k-j}`.

This is the one-step recurrence used for the quantitative central limit theorem for i.i.d. sums
(Talagrand, Spin Glasses, proof of Theorem 1.4.11, Eq. (1.122)).

## Main declarations

* `ProbabilityTheory.integrable_pow_sum_pi`: powers of `S_n` are integrable.
* `ProbabilityTheory.integral_pow_sum_pi_succ`: the recurrence.
* `ProbabilityTheory.integral_sum_pow_two_three_four_pi`: the exact second, third and fourth
  moments of a sum of centered i.i.d. variables.
* `ProbabilityTheory.integral_sub_integral_pow_of_abs_le`: centered moments of a variable below an
  envelope with moments of all orders.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, after Eq. (1.122).
-/

@[expose] public section

open MeasureTheory Finset

namespace ProbabilityTheory

variable {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {f : Ω → 𝕜}

/-- Every power of a finite sum of variables with integrable powers is integrable; no
independence is needed. The variables take values in any normed division ring. -/
theorem integrable_pow_finsetSum {Ω' ι R : Type*} [NormedDivisionRing R]
    {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω'}
    [IsFiniteMeasure μ] (s : Finset ι) {X : ι → Ω' → R} (k : ℕ)
    (hint : ∀ i ∈ s, ∀ j ≤ k, Integrable (fun ω => X i ω ^ j) μ) :
    Integrable (fun ω => (∑ i ∈ s, X i ω) ^ k) μ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hmem : ∀ i ∈ s, MemLp (X i) k μ := fun i hi => by
    have hm : AEStronglyMeasurable (X i) μ := by
      simpa only [pow_one] using
        (hint i hi 1 (Nat.one_le_iff_ne_zero.2 hk)).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hm (by exact_mod_cast hk) (by simp)).1 ?_
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, norm_pow] using (hint i hi k le_rfl).norm
  have hs : MemLp (fun ω => ∑ i ∈ s, X i ω) k μ := memLp_finsetSum s hmem
  refine (hs.integrable_norm_pow hk).mono' ?_ (ae_of_all _ fun ω => (norm_pow _ _).le)
  exact hs.aestronglyMeasurable.pow k

/-- **Centered moments of a variable below an envelope:** if `|F| ≤ G`, where `G` has moments of
all orders and the mean of `G` is at most `c`, then `F - 𝔼 F` has the mean zero and moments of all
orders, and `|𝔼 (F - 𝔼 F)^j| ≤ 𝔼 (G + c)^j`. -/
theorem integral_sub_integral_pow_of_abs_le {F G : Ω → ℝ} (hF : AEStronglyMeasurable F ν)
    (hG : ∀ j : ℕ, MemLp G j ν) (hle : ∀ x, |F x| ≤ G x) {c : ℝ} (hc : ∫ x, G x ∂ν ≤ c) :
    ∫ x, (F x - ∫ y, F y ∂ν) ∂ν = 0 ∧
      (∀ j : ℕ, Integrable (fun x => (F x - ∫ y, F y ∂ν) ^ j) ν) ∧
      ∀ j : ℕ, |∫ x, (F x - ∫ y, F y ∂ν) ^ j ∂ν| ≤ ∫ x, (G x + c) ^ j ∂ν := by
  have hGi : Integrable G ν := memLp_one_iff_integrable.1 (by simpa using hG 1)
  have hFi : Integrable F ν := hGi.mono' hF (ae_of_all _ hle)
  have hb (x : Ω) : |F x - ∫ y, F y ∂ν| ≤ G x + c := (abs_sub _ _).trans (add_le_add (hle x)
    ((abs_integral_le_integral_abs.trans (integral_mono hFi.abs hGi hle)).trans hc))
  have hdom (j : ℕ) : Integrable (fun x => (G x + c) ^ j) ν :=
    ((hG j).add (memLp_const c)).integrable_norm_pow'.congr (ae_of_all _ fun x => by
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans (hb x))])
  have hbj (j : ℕ) (x : Ω) : ‖(F x - ∫ y, F y ∂ν) ^ j‖ ≤ (G x + c) ^ j := by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x) j
  refine ⟨?_, fun j => (hdom j).mono' ((hF.sub aestronglyMeasurable_const).pow j)
    (ae_of_all _ (hbj j)), fun j => norm_integral_le_of_norm_le (hdom j) (ae_of_all _ (hbj j))⟩
  exact (integral_sub hFi (integrable_const _)).trans (by simp)

/-- **Moments of a sum of two independent variables:**
`𝔼 (X + Y)^k = ∑_{j ≤ k} C(k, j) 𝔼 X^j 𝔼 Y^{k-j}`, for variables valued in any `RCLike`
field. -/
theorem integral_add_pow_of_indepFun {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω'}
    {X Y : Ω' → 𝕜} (h : IndepFun X Y μ) (k : ℕ)
    (hX : ∀ j ≤ k, Integrable (fun ω => X ω ^ j) μ)
    (hY : ∀ j ≤ k, Integrable (fun ω => Y ω ^ j) μ) :
    ∫ ω, (X ω + Y ω) ^ k ∂μ =
      ∑ j ∈ range (k + 1), (k.choose j : 𝕜) * (∫ ω, X ω ^ j ∂μ) *
        ∫ ω, Y ω ^ (k - j) ∂μ := by
  have hind : ∀ i j : ℕ, IndepFun (fun ω => X ω ^ i) (fun ω => Y ω ^ j) μ := fun i j =>
    h.comp (φ := fun x : 𝕜 => x ^ i) (ψ := fun y : 𝕜 => y ^ j) (by fun_prop) (by fun_prop)
  simp_rw [add_pow]
  have hle : ∀ j ∈ range (k + 1), j ≤ k := fun j hj => Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hi : ∀ j ∈ range (k + 1),
      Integrable (fun ω => X ω ^ j * Y ω ^ (k - j) * (k.choose j : 𝕜)) μ := fun j hj =>
    ((hind j (k - j)).integrable_mul (hX j (hle j hj)) (hY _ (Nat.sub_le _ _))).mul_const _
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_mul_const, (hind j (k - j)).integral_fun_mul_eq_mul_integral
    (hX j (hle j hj)).aestronglyMeasurable (hY _ (Nat.sub_le _ _)).aestronglyMeasurable]
  ring

/-- The `k`-th power of the i.i.d. sum `S_n` is integrable if the powers of `f` up to order `k`
are (`f` valued in any `RCLike` field). -/
theorem integrable_pow_sum_pi {k : ℕ} (hint : ∀ j ≤ k, Integrable (fun x => f x ^ j) ν)
    (n : ℕ) :
    Integrable (fun y : Fin n → Ω => (∑ i, f (y i)) ^ k) (Measure.pi fun _ : Fin n => ν) :=
  integrable_pow_finsetSum Finset.univ (X := fun i (y : Fin n → Ω) => f (y i)) k
    fun i _ j hj => ((measurePreserving_eval (fun _ : Fin n => ν) i).integrable_comp
      (hint j hj).aestronglyMeasurable).2 (hint j hj)

/-- **The recurrence for the moments of an i.i.d. sum:**
`𝔼 S_{n+1}^k = ∑_{j ≤ k} C(k, j) (∫ f^j dν) 𝔼 S_n^{k-j}`, for `f` valued in any `RCLike`
field. -/
theorem integral_pow_sum_pi_succ {k : ℕ} (hint : ∀ j ≤ k, Integrable (fun x => f x ^ j) ν)
    (n : ℕ) :
    ∫ y : Fin (n + 1) → Ω, (∑ i, f (y i)) ^ k ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
      ∑ j ∈ range (k + 1), (k.choose j : 𝕜) * (∫ x, f x ^ j ∂ν) *
        ∫ y : Fin n → Ω, (∑ i, f (y i)) ^ (k - j) ∂(Measure.pi fun _ : Fin n => ν) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0
  have hcomp : (fun y : Fin (n + 1) → Ω => (∑ i, f (y i)) ^ k) =
      (fun p : Ω × (Fin n → Ω) => (f p.1 + ∑ i, f (p.2 i)) ^ k) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0) := by
    funext y
    simp [Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_apply]
    rfl
  rw [hcomp]
  refine (hmp.integral_comp' (fun p : Ω × (Fin n → Ω) => (f p.1 + ∑ i, f (p.2 i)) ^ k)).trans ?_
  have hf : AEMeasurable f ν := by
    simpa only [pow_one] using
      (hint 1 (Nat.one_le_iff_ne_zero.2 hk)).aestronglyMeasurable.aemeasurable
  have hS : AEMeasurable (fun y : Fin n → Ω => ∑ i, f (y i))
      (Measure.pi fun _ : Fin n => ν) :=
    Finset.aemeasurable_fun_sum _ fun i _ => hf.comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : Fin n => ν) i).quasiMeasurePreserving
  rw [integral_add_pow_of_indepFun (indepFun_prod₀ hf hS) k
    (fun j hj => (hint j hj).comp_fst _)
    (fun j hj => (integrable_pow_sum_pi (fun i hi => hint i (hi.trans hj)) n).comp_snd _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_fun_fst (fun x => f x ^ j),
    integral_fun_snd (fun y : Fin n → Ω => (∑ i, f (y i)) ^ (k - j)), probReal_univ, probReal_univ,
    one_smul, one_smul]

/-- **Exact low moments of a centered i.i.d. sum.** With `μ_j = ∫ f^j dν` and `μ_1 = 0`:
`𝔼 S_n² = n μ_2`, `𝔼 S_n³ = n μ_3` and `𝔼 S_n⁴ = n μ_4 + 3 n (n - 1) μ_2²`. -/
theorem integral_sum_pow_two_three_four_pi (hint : ∀ j ≤ 4, Integrable (fun x => f x ^ j) ν)
    (h0 : ∫ x, f x ∂ν = 0) (n : ℕ) :
    ∫ y : Fin n → Ω, (∑ i, f (y i)) ^ 2 ∂(Measure.pi fun _ : Fin n => ν) =
        n * ∫ x, f x ^ 2 ∂ν ∧
      ∫ y : Fin n → Ω, (∑ i, f (y i)) ^ 3 ∂(Measure.pi fun _ : Fin n => ν) =
        n * ∫ x, f x ^ 3 ∂ν ∧
      ∫ y : Fin n → Ω, (∑ i, f (y i)) ^ 4 ∂(Measure.pi fun _ : Fin n => ν) =
        n * ∫ x, f x ^ 4 ∂ν + 3 * n * (n - 1) * (∫ x, f x ^ 2 ∂ν) ^ 2 := by
  have h1 : ∀ m : ℕ, ∫ y : Fin m → Ω, (∑ i, f (y i)) ^ 1
      ∂(Measure.pi fun _ : Fin m => ν) = 0 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [integral_pow_sum_pi_succ (fun j hj => hint j (hj.trans (by norm_num)))]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, pow_zero, pow_one,
        h0] at ih ⊢
      simp [ih]
  simp only [pow_one] at h1
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h2, h3, h4⟩ := ih
    refine ⟨?_, ?_, ?_⟩ <;>
      rw [integral_pow_sum_pi_succ (fun j hj => hint j (hj.trans (by norm_num)))] <;>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self,
        pow_zero, pow_one, h0, h1, h2, h3, h4, Nat.reduceSub, Nat.choose, Nat.cast_add,
        Nat.cast_one, integral_const, probReal_univ, one_smul,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] <;>
      ring

end ProbabilityTheory
