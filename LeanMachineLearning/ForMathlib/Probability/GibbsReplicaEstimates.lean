/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.GibbsReplicaProduct
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FreshReplicas
public import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment

/-!
# Estimates for replica differences and replica pair averages

Cauchy–Schwarz bounds for `replicaDiff` and `replicaPairAverage` under a probability measure,
when the extra observable is controlled by a function with a finite fourth moment. These are
the estimates behind the `L²` control of a derivative along a Gibbs path.
-/

@[expose] public section

open Function ProbabilityTheory

namespace MeasureTheory

/-- Pointwise bound on `|replicaDiff G f g|` when `|g(x)| ≤ B * ε(x)²` under a probability
measure `G`: `|replicaDiff G f g| ≤ 2 * |R| * B * √(⟨f²⟩) * √(⟨ε⁴⟩)`. -/
theorem abs_replicaDiff_le_of_le_mul_sq {α R : Type*} [MeasurableSpace α] [Fintype R]
    {G : Measure α} [IsProbabilityMeasure G] {f : (R → α) → ℝ} {g : α → ℝ} {ε : α → ℝ} {B : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hB : 0 ≤ B)
    (hgb : ∀ x, |g x| ≤ B * ε x ^ 2)
    (hf2 : Integrable (fun σ : R → α => f σ ^ 2) (Measure.pi fun _ : R => G))
    (hε4 : Integrable (fun x : α => ε x ^ 4) G) :
    |replicaDiff G f g| ≤
      2 * (Fintype.card R : ℝ) * B *
        Real.sqrt (∫ σ : R → α, f σ ^ 2 ∂(Measure.pi fun _ : R => G)) *
        Real.sqrt (∫ x : α, ε x ^ 4 ∂G) := by
  set μ_opt : Measure (Option R → α) := Measure.pi fun _ : Option R => G
  have hterm : ∀ o : Option R,
      |∫ σ : Option R → α, f (fun r => σ (some r)) * g (σ o) ∂μ_opt| ≤
        B * Real.sqrt (∫ σ : R → α, f σ ^ 2 ∂(Measure.pi fun _ : R => G)) *
          Real.sqrt (∫ x : α, ε x ^ 4 ∂G) := by
    intro o
    have hmp_f : MeasurePreserving (fun σ : Option R → α => fun r : R => σ (some r))
        μ_opt (Measure.pi fun _ : R => G) :=
      measurePreserving_pi_comp_injective G (Option.some_injective R)
    have hmp_o : MeasurePreserving (fun σ : Option R → α => σ o) μ_opt G :=
      measurePreserving_eval (fun _ => G) o
    have hF2 : Integrable (fun σ : Option R → α => f (fun r => σ (some r)) ^ 2) μ_opt :=
      hmp_f.integrable_comp_of_integrable hf2
    have hE4 : Integrable (fun σ : Option R → α => ε (σ o) ^ 4) μ_opt :=
      hmp_o.integrable_comp_of_integrable hε4
    have hG2 : Integrable (fun σ : Option R → α => g (σ o) ^ 2) μ_opt :=
      (hE4.const_mul (B ^ 2)).mono'
        ((hg.comp (measurable_pi_apply o)).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun σ => by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hgb (σ o)) 2).trans_eq (by ring))
    have hF_mem : MemLp (fun σ : Option R → α => f (fun r => σ (some r))) 2 μ_opt :=
      (memLp_two_iff_integrable_sq (hf.comp hmp_f.measurable).aestronglyMeasurable).2 hF2
    have hG_mem : MemLp (fun σ : Option R → α => g (σ o)) 2 μ_opt :=
      (memLp_two_iff_integrable_sq (hg.comp (measurable_pi_apply o)).aestronglyMeasurable).2 hG2
    have hF2_eq : ∫ σ : Option R → α, f (fun r => σ (some r)) ^ 2 ∂μ_opt =
        ∫ σ : R → α, f σ ^ 2 ∂(Measure.pi fun _ : R => G) :=
      integral_pi_comp_injective G (Option.some_injective R) (fun σ : R → α => f σ ^ 2)
        (hf.pow_const 2).aestronglyMeasurable
    have hG2_le : ∫ σ : Option R → α, g (σ o) ^ 2 ∂μ_opt ≤ B ^ 2 * ∫ x : α, ε x ^ 4 ∂G := by
      have h1 : ∫ σ : Option R → α, g (σ o) ^ 2 ∂μ_opt ≤
          ∫ σ : Option R → α, B ^ 2 * ε (σ o) ^ 4 ∂μ_opt :=
        integral_mono hG2 (hE4.const_mul _) fun σ => by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hgb (σ o)) 2).trans_eq (by ring)
      rw [integral_const_mul,
        integral_pi_eval G o (fun x : α => ε x ^ 4) hε4.aestronglyMeasurable] at h1
      exact h1
    have hcs := abs_integral_mul_le_of_integral_sq_le hF_mem hG_mem
      (Real.sqrt_nonneg _) (mul_nonneg hB (Real.sqrt_nonneg (∫ x : α, ε x ^ 4 ∂G)))
      (by rw [hF2_eq, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)])
      (hG2_le.trans_eq (by rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => by positivity)]))
    exact hcs.trans_eq (by ring)
  rw [replicaDiff_eq]
  set M_val : ℝ := B * Real.sqrt (∫ σ : R → α, f σ ^ 2 ∂(Measure.pi fun _ : R => G)) *
      Real.sqrt (∫ x : α, ε x ^ 4 ∂G)
  have h1 : |∑ r : R, ∫ σ : Option R → α, f (fun j => σ (some j)) * g (σ (some r)) ∂μ_opt| ≤
      (Fintype.card R : ℝ) * M_val := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun r _ => hterm (some r)).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  have h2 : |(Fintype.card R : ℝ) *
      ∫ σ : Option R → α, f (fun j => σ (some j)) * g (σ none) ∂μ_opt| ≤
      (Fintype.card R : ℝ) * M_val := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hterm none) (Nat.cast_nonneg _)
  exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

/-- Pointwise bound on `|replicaPairAverage G f (fun a b => u a * u b)|` when `|u(x)| ≤ B * |ε(x)|`
under a probability measure `G`:
`|replicaPairAverage G f (u ⊗ u)| ≤ 3 * (|R| + 1)² * B² * √(⟨f²⟩) * √(⟨ε⁴⟩)`. -/
theorem abs_replicaPairAverage_le_of_le_mul_abs {α R : Type*} [MeasurableSpace α]
    [Fintype R] [LinearOrder R] {G : Measure α} [IsProbabilityMeasure G]
    {f : (R → α) → ℝ} {u ε : α → ℝ} {B : ℝ} (hf : Measurable f) (hu : Measurable u) (hB : 0 ≤ B)
    (hub : ∀ x, |u x| ≤ B * |ε x|)
    (hf2 : Integrable (fun σ : R → α => f σ ^ 2) (Measure.pi fun _ : R => G))
    (hε4 : Integrable (fun x : α => ε x ^ 4) G) :
    |replicaPairAverage G f (fun a b => u a * u b)| ≤
      3 * ((Fintype.card R : ℝ) + 1) ^ 2 * B ^ 2 *
        Real.sqrt (∫ σ : R → α, f σ ^ 2 ∂(Measure.pi fun _ : R => G)) *
        Real.sqrt (∫ x : α, ε x ^ 4 ∂G) := by
  set μ_2 : Measure (Option (Option R) → α) := Measure.pi fun _ : Option (Option R) => G
  have hmp_f : MeasurePreserving
      (fun τ : Option (Option R) → α => fun r : R => τ (some (some r)))
      μ_2 (Measure.pi fun _ : R => G) :=
    measurePreserving_pi_comp_injective G
      ((Option.some_injective (Option R)).comp (Option.some_injective R))
  have hF2 : Integrable (fun τ : Option (Option R) → α => f (fun r => τ (some (some r))) ^ 2) μ_2 :=
    hmp_f.integrable_comp_of_integrable hf2
  have hF_mem : MemLp (fun τ : Option (Option R) → α => f (fun r => τ (some (some r)))) 2 μ_2 :=
    (memLp_two_iff_integrable_sq (hf.comp hmp_f.measurable).aestronglyMeasurable).2 hF2
  have hF2_eq : ∫ τ : Option (Option R) → α, f (fun r => τ (some (some r))) ^ 2 ∂μ_2 =
      ∫ σ : R → α, f σ ^ 2 ∂(Measure.pi fun _ : R => G) :=
    integral_pi_comp_injective G ((Option.some_injective (Option R)).comp (Option.some_injective R))
      (fun σ : R → α => f σ ^ 2) (hf.pow_const 2).aestronglyMeasurable
  have hpair_int : ∀ a b : Option (Option R),
      Integrable (fun τ : Option (Option R) → α => (u (τ a) * u (τ b)) ^ 2) μ_2 ∧
        ∫ τ : Option (Option R) → α, (u (τ a) * u (τ b)) ^ 2 ∂μ_2 ≤
          B ^ 4 * ∫ x : α, ε x ^ 4 ∂G := fun a b => by
    have hE4 : ∀ o : Option (Option R), Integrable (fun τ => ε (τ o) ^ 4) μ_2 := fun o =>
      (measurePreserving_eval (fun _ => G) o).integrable_comp_of_integrable hε4
    have hpt : ∀ τ : Option (Option R) → α,
        (u (τ a) * u (τ b)) ^ 2 ≤ B ^ 4 * ((ε (τ a) ^ 4 + ε (τ b) ^ 4) / 2) := fun τ => by
      have h1 : |u (τ a) * u (τ b)| ≤ B ^ 2 * (|ε (τ a)| * |ε (τ b)|) := by
        rw [abs_mul]
        exact (mul_le_mul (hub _) (hub _) (abs_nonneg _) (mul_nonneg hB (abs_nonneg _))).trans_eq
          (by ring)
      have h2 : (u (τ a) * u (τ b)) ^ 2 ≤ B ^ 4 * (ε (τ a) ^ 2 * ε (τ b) ^ 2) := by
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq ?_
        rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
      have ham : ε (τ a) ^ 2 * ε (τ b) ^ 2 ≤ (ε (τ a) ^ 4 + ε (τ b) ^ 4) / 2 := by
        have hsq := sq_nonneg (ε (τ a) ^ 2 - ε (τ b) ^ 2)
        have hid : (ε (τ a) ^ 2 - ε (τ b) ^ 2) ^ 2 =
            ε (τ a) ^ 4 + ε (τ b) ^ 4 - 2 * (ε (τ a) ^ 2 * ε (τ b) ^ 2) := by ring
        linarith only [hsq, hid]
      exact h2.trans (mul_le_mul_of_nonneg_left ham (by positivity))
    have hdom : Integrable (fun τ => B ^ 4 * ((ε (τ a) ^ 4 + ε (τ b) ^ 4) / 2)) μ_2 :=
      (((hE4 a).add (hE4 b)).div_const 2).const_mul (B ^ 4)
    have hi : Integrable (fun τ => (u (τ a) * u (τ b)) ^ 2) μ_2 :=
      hdom.mono' (((hu.comp (measurable_pi_apply a)).mul
        (hu.comp (measurable_pi_apply b))).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun τ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt τ)
    refine ⟨hi, (integral_mono hi hdom hpt).trans_eq ?_⟩
    rw [integral_const_mul, integral_div, integral_add (hE4 a) (hE4 b),
      integral_pi_eval G a (fun x : α => ε x ^ 4) hε4.aestronglyMeasurable,
      integral_pi_eval G b (fun x : α => ε x ^ 4) hε4.aestronglyMeasurable]
    ring
  -- Bound the L² norm of `replicaPairCombination (u ⊗ u)` via Minkowski / triangle inequality
  set k : ℝ := (Fintype.card R : ℝ)
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  set K_fn : α → α → ℝ := fun a b => u a * u b
  have hterm_mem : ∀ a b : Option (Option R),
      MemLp (fun τ : Option (Option R) → α => K_fn (τ a) (τ b)) 2 μ_2 := fun a b =>
    (memLp_two_iff_integrable_sq ((hu.comp (measurable_pi_apply a)).mul
      (hu.comp (measurable_pi_apply b))).aestronglyMeasurable).2 (hpair_int a b).1
  have hterm_cs : ∀ a b : Option (Option R),
      |∫ τ : Option (Option R) → α, f (fun r => τ (some (some r))) * K_fn (τ a) (τ b) ∂μ_2| ≤
        B ^ 2 * Real.sqrt (∫ σ : R → α, f σ ^ 2 ∂(Measure.pi fun _ : R => G)) *
          Real.sqrt (∫ x : α, ε x ^ 4 ∂G) := fun a b => by
    have hcs := abs_integral_mul_le_of_integral_sq_le hF_mem (hterm_mem a b)
      (Real.sqrt_nonneg _) (mul_nonneg (sq_nonneg B) (Real.sqrt_nonneg (∫ x : α, ε x ^ 4 ∂G)))
      (by rw [hF2_eq, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)])
      ((hpair_int a b).2.trans_eq (by
        rw [mul_pow, ← pow_mul, Real.sq_sqrt (integral_nonneg fun _ => by positivity)]))
    exact hcs.trans_eq (by ring)
  have hterm_int : ∀ a b : Option (Option R),
      Integrable (fun τ : Option (Option R) → α =>
        f (fun r => τ (some (some r))) * K_fn (τ a) (τ b)) μ_2 := fun a b =>
    hF_mem.integrable_mul (hterm_mem a b)
  set M_val : ℝ := B ^ 2 * Real.sqrt (∫ σ : R → α, f σ ^ 2 ∂(Measure.pi fun _ : R => G)) *
      Real.sqrt (∫ x : α, ε x ^ 4 ∂G)
  have hM0 : 0 ≤ M_val := by positivity
  rw [replicaPairAverage_eq]
  have hexpand : (fun τ : Option (Option R) → α =>
      f (fun r => τ (some (some r))) * replicaPairCombination K_fn τ) =
      fun τ => (∑ p ∈ Finset.univ.filter (fun p : R × R => p.1 < p.2),
          f (fun r => τ (some (some r))) * K_fn (τ (some (some p.1))) (τ (some (some p.2)))) -
        k * (∑ r : R, f (fun j => τ (some (some j))) * K_fn (τ (some (some r))) (τ (some none))) +
        (k * (k + 1) / 2) *
          (f (fun j => τ (some (some j))) * K_fn (τ (some none)) (τ none)) := by
    funext τ
    rw [replicaPairCombination_eq, mul_add, mul_sub, Finset.mul_sum, mul_left_comm _ k,
      Finset.mul_sum, mul_left_comm _ (k * (k + 1) / 2)]
  rw [hexpand]
  set t1 : (Option (Option R) → α) → ℝ := fun τ =>
    ∑ p ∈ Finset.univ.filter (fun p : R × R => p.1 < p.2),
      f (fun r => τ (some (some r))) * K_fn (τ (some (some p.1))) (τ (some (some p.2)))
  set t2 : (Option (Option R) → α) → ℝ := fun τ =>
    k * ∑ r : R, f (fun j => τ (some (some j))) * K_fn (τ (some (some r))) (τ (some none))
  set t3 : (Option (Option R) → α) → ℝ := fun τ =>
    (k * (k + 1) / 2) * (f (fun j => τ (some (some j))) * K_fn (τ (some none)) (τ none))
  have hi1 : Integrable t1 μ_2 := integrable_finsetSum _ fun p _ => hterm_int _ _
  have hi2 : Integrable t2 μ_2 := (integrable_finsetSum _ fun r _ => hterm_int _ _).const_mul k
  have hi3 : Integrable t3 μ_2 := (hterm_int _ _).const_mul _
  have hi12 : Integrable (fun τ => t1 τ - t2 τ) μ_2 := hi1.sub hi2
  change |∫ τ, ((t1 τ - t2 τ) + t3 τ) ∂μ_2| ≤ _
  rw [integral_add hi12 hi3, integral_sub hi1 hi2]
  dsimp only [t1, t2, t3]
  rw [integral_finsetSum _ fun p _ => hterm_int _ _,
    integral_const_mul, integral_finsetSum _ fun r _ => hterm_int _ _, integral_const_mul]
  have hb1 : |∑ p ∈ Finset.univ.filter (fun p : R × R => p.1 < p.2),
      ∫ τ, f (fun r => τ (some (some r))) * K_fn (τ (some (some p.1))) (τ (some (some p.2))) ∂μ_2| ≤
      k ^ 2 * M_val := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun p _ => hterm_cs _ _).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hM0
    rw [sq, ← Nat.cast_mul, ← Fintype.card_prod]
    exact_mod_cast Finset.card_filter_le _ _
  have hb2 : |k * ∑ r : R,
      ∫ τ, f (fun j => τ (some (some j))) * K_fn (τ (some (some r))) (τ (some none)) ∂μ_2| ≤
      k ^ 2 * M_val := by
    rw [abs_mul, abs_of_nonneg hk0, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun r _ => hterm_cs _ _).trans_eq ?_)) hk0
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hb3 : |(k * (k + 1) / 2) *
      ∫ τ, f (fun j => τ (some (some j))) * K_fn (τ (some none)) (τ none) ∂μ_2| ≤
      (k + 1) ^ 2 * M_val := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by nlinarith) (hterm_cs _ _) (abs_nonneg _) (by positivity)
  have hk_le : k ^ 2 * M_val ≤ (k + 1) ^ 2 * M_val :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk0 (by linarith) 2) hM0
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add hb1 hb2)) hb3).trans ?_
  have : 3 * (k + 1) ^ 2 * B ^ 2 *
      Real.sqrt (∫ σ : R → α, f σ ^ 2 ∂(Measure.pi fun _ : R => G)) *
      Real.sqrt (∫ x : α, ε x ^ 4 ∂G) = 3 * (k + 1) ^ 2 * M_val := by ring
  rw [this]; linarith

end MeasureTheory
