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

section OverlapMoments

open scoped RealInnerProductSpace

private theorem integral_prod_mul_inner_sub_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ] (c m : ℝ)
    (h4 : Integrable (fun x : E => ‖x‖ ^ 4) μ) :
    Integrable (fun p : E × E => (c * ⟪p.1, p.2⟫ - m) ^ 2) (μ.prod μ) ∧
      ∫ p : E × E, (c * ⟪p.1, p.2⟫ - m) ^ 2 ∂(μ.prod μ) ≤
        2 * (c ^ 2 * (∫ x, ‖x‖ ^ 4 ∂μ) + m ^ 2) := by
  let U : E × E → ℝ := fun p => (c * ⟪p.1, p.2⟫ - m) ^ 2
  let V : E × E → ℝ := fun p => c ^ 2 * (‖p.1‖ ^ 4 + ‖p.2‖ ^ 4) + 2 * m ^ 2
  have hVm : Integrable V (μ.prod μ) :=
    ((((measurePreserving_fst (μ := μ) (ν := μ)).integrable_comp_of_integrable h4).add
        ((measurePreserving_snd (μ := μ) (ν := μ)).integrable_comp_of_integrable h4)
      ).const_mul _).add (integrable_const _)
  have hUm : Measurable U := by dsimp only [U]; fun_prop
  have hpt (p : E × E) : U p ≤ V p := by
    have hinner := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p.1 p.2) 2
    rw [sq_abs, mul_pow] at hinner
    have hmul := mul_le_mul_of_nonneg_left hinner (sq_nonneg c)
    have hnorm := mul_nonneg (sq_nonneg c) (sq_nonneg (‖p.1‖ ^ 2 - ‖p.2‖ ^ 2))
    dsimp only [U, V]
    nlinarith [sq_nonneg (c * ⟪p.1, p.2⟫ + m)]
  have hUi : Integrable U (μ.prod μ) :=
    hVm.mono' hUm.aestronglyMeasurable (ae_of_all _ fun p =>
      (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpt p))
  refine ⟨hUi, (integral_mono hUi hVm hpt).trans_eq ?_⟩
  dsimp only [V]
  rw [integral_add, integral_const_mul, integral_add,
    integral_prod_fun_fst_of_isProbabilityMeasure μ μ (fun x : E => ‖x‖ ^ 4),
    integral_prod_fun_snd_of_isProbabilityMeasure μ μ (fun x : E => ‖x‖ ^ 4),
    integral_const, probReal_univ, one_smul]
  · ring
  · exact measurePreserving_fst.integrable_comp_of_integrable h4
  · exact measurePreserving_snd.integrable_comp_of_integrable h4
  · exact (((measurePreserving_fst (μ := μ) (ν := μ)).integrable_comp_of_integrable h4).add
      ((measurePreserving_snd (μ := μ) (ν := μ)).integrable_comp_of_integrable h4)).const_mul _
  · exact integrable_const _

/-- Quenched fourth norm moments bound both centered overlap second moments for a measurable
family of tilted probability laws on a real Hilbert space. -/
theorem integral_integral_centered_overlaps_sq_le_of_norm_moments
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E) [SFinite μ]
    {e : Ω → E → ℝ} (hem : Measurable fun p : Ω × E => e p.1 p.2) {c B : ℝ} (hc : 0 ≤ c) :
    let G (d : Ω) := μ.tilted (e d)
    let R (x : E) := c * ‖x‖ ^ 2
    let T (p : E × E) := c * ⟪p.1, p.2⟫
    let ρ := ∫ d, ∫ x, R x ∂(G d) ∂P
    let q := ∫ d, ∫ p, T p ∂((G d).prod (G d)) ∂P
    (∀ d, IsProbabilityMeasure (G d)) →
    (∀ d, Integrable (fun x : E => ‖x‖ ^ 4) (G d)) →
    Integrable (fun d => ∫ x, R x ∂(G d)) P → ρ ≤ B →
    Integrable (fun d => ∫ x, ‖x‖ ^ 4 ∂(G d)) P →
    c ^ 2 * (∫ d, ∫ x, ‖x‖ ^ 4 ∂(G d) ∂P) ≤ B ^ 2 →
      (Integrable (fun d => ∫ x, (R x - ρ) ^ 2 ∂(G d)) P ∧
        ∫ d, ∫ x, (R x - ρ) ^ 2 ∂(G d) ∂P ≤ 4 * B ^ 2) ∧
      (Integrable (fun d => ∫ p, (T p - q) ^ 2 ∂((G d).prod (G d))) P ∧
        ∫ d, ∫ p, (T p - q) ^ 2 ∂((G d).prod (G d)) ∂P ≤ 4 * B ^ 2) := by
  intro G R T ρ q hprob h4d hRi hρB h4i h4
  have h2d (d : Ω) : MemLp (fun x : E => x) 2 (G d) := by
    refine (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 ?_
    refine ((integrable_const (1 : ℝ)).add (h4d d)).mono'
      (measurable_norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    change ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 4
    nlinarith [sq_nonneg (‖x‖ ^ 2 - 1), sq_nonneg ‖x‖]
  have hρpos : 0 ≤ ρ := integral_nonneg fun _ => integral_nonneg fun _ =>
    mul_nonneg hc (sq_nonneg _)
  let b (d : Ω) : E := ∫ x, x ∂(G d)
  have hb_m : StronglyMeasurable b :=
    stronglyMeasurable_integral_tilted_dep (μ := μ)
      (e := e) (Y := fun _ x => x) hem measurable_snd.stronglyMeasurable
  have hqm : Measurable (fun d => c * ‖b d‖ ^ 2) :=
    (hb_m.norm.measurable.pow_const 2).const_mul c
  have heq (d : Ω) :
      (∫ p, T p ∂((G d).prod (G d))) = c * ‖b d‖ ^ 2 := by
    have hi := (h2d d).integrable one_le_two
    simp only [T, integral_const_mul]
    have h := integral_prod_bilin (innerSL ℝ) hi hi
    have h' : (∫ p : E × E, ⟪p.1, p.2⟫ ∂((G d).prod (G d))) = ⟪b d, b d⟫ := h
    rw [h', real_inner_self_eq_norm_sq]
  have hqpos : 0 ≤ q := by
    simp only [q, heq]
    exact integral_nonneg fun _ => mul_nonneg hc (sq_nonneg _)
  have hqB : q ≤ B := by
    simp only [q, heq]
    have hpt : ∀ d, c * ‖b d‖ ^ 2 ≤ ∫ x, R x ∂(G d) := fun d => by
      simp only [R, integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (sq_norm_integral_le_integral_sq_norm (h2d d)) hc
    have hqi := hRi.mono' hqm.aestronglyMeasurable (ae_of_all _ fun d => by
      rw [Real.norm_of_nonneg (mul_nonneg hc (sq_nonneg (‖b d‖)))]
      exact hpt d)
    exact (integral_mono hqi hRi hpt).trans hρB
  let U (d : Ω) :=
    2 * (c ^ 2 * (∫ x, ‖x‖ ^ 4 ∂(G d)) + B ^ 2)
  have hUi : Integrable U P :=
    ((h4i.const_mul (c ^ 2)).add (integrable_const _)).const_mul _
  have hUB : ∫ d, U d ∂P ≤ 4 * B ^ 2 := by
    simp only [U]
    rw [integral_const_mul,
      integral_add (h4i.const_mul (c ^ 2)) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    linarith [h4]
  have hRd (d : Ω) :
      (∫ x, (R x - ρ) ^ 2 ∂(G d)) ≤ U d := by
    have h := (integral_add_pow_two_mul_le (μ := G d) (k := 1)
      (X := R) (Y := fun _ => -ρ) (((measurable_norm.pow_const 2).const_mul c).aestronglyMeasurable)
      aestronglyMeasurable_const
      (by simpa only [R, Nat.reduceMul, mul_pow, ← pow_mul] using (h4d d).const_mul (c ^ 2))
      (integrable_const _)).2
    simp only [Nat.reduceMul, Nat.reduceSub, pow_one, ← sub_eq_add_neg, neg_sq, integral_const,
      probReal_univ, one_smul, R, mul_pow, ← pow_mul, integral_const_mul] at h
    exact h.trans (by
      dsimp only [U]
      gcongr)
  have hRm : Measurable (fun d => ∫ x, (R x - ρ) ^ 2 ∂(G d)) :=
    measurable_integral_tilted hem (((measurable_norm.pow_const 2).const_mul c).sub_const
      ρ |>.pow_const 2)
  have hTd (d : Ω) :
      Integrable (fun p => (T p - q) ^ 2) ((G d).prod (G d)) ∧
        (∫ p, (T p - q) ^ 2 ∂((G d).prod (G d))) ≤ U d := by
    obtain ⟨hi, hle⟩ := integral_prod_mul_inner_sub_sq_le (G d) c q (h4d d)
    exact ⟨hi, hle.trans (by
      dsimp only [U]
      gcongr)⟩
  have hT : Measurable T := by dsimp only [T]; fun_prop
  have hTm : Measurable (fun d => ∫ p, (T p - q) ^ 2 ∂((G d).prod (G d))) :=
    measurable_integral_prod_tilted_dep hem (((hT.sub_const q).pow_const 2).comp measurable_snd)
      (fun d => (hTd d).1)
  have hfin {F : Ω → ℝ} (hF : Measurable F)
      (h0 : ∀ d, 0 ≤ F d) (hle : ∀ d, F d ≤ U d) :
      Integrable F P ∧ ∫ d, F d ∂P ≤ 4 * B ^ 2 := by
    have hi := hUi.mono' hF.aestronglyMeasurable
      (ae_of_all _ fun d => (Real.norm_of_nonneg (h0 d)).trans_le (hle d))
    exact ⟨hi, (integral_mono hi hUi hle).trans hUB⟩
  exact ⟨hfin hRm (fun _ => integral_nonneg fun _ => sq_nonneg _) hRd,
    hfin hTm (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun d => (hTd d).2)⟩

/-- A centered, scaled inner product of any two coordinates is polynomially bounded.
Evaluation of the same coordinate twice is allowed. -/
theorem abs_scaled_inner_sub_le_prod_one_add_norm {Γ E R : Type*}
    [SeminormedAddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype R] {X : Γ → E} (hX : ∀ x, ‖X x‖ ≤ ‖x‖) (c m : ℝ)
    (a b : R) (σ : R → Γ) :
    |c * ⟪X (σ a), X (σ b)⟫ - m| ≤ (|c| + |m|) * ∏ i, (1 + ‖σ i‖) ^ 2 := by
  let P : ℝ := ∏ i, (1 + ‖σ i‖)
  have hOne (i : R) : 1 ≤ 1 + ‖σ i‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hP : 1 ≤ P := Finset.one_le_prod₀ fun i _ => hOne i
  have hnorm (i : R) : ‖X (σ i)‖ ≤ P := by
    refine (hX _).trans ((le_add_of_nonneg_left zero_le_one).trans ?_)
    exact (Finset.le_prod_max_one (Finset.mem_univ i) (fun j => 1 + ‖σ j‖)).trans_eq
      (Finset.prod_congr rfl fun j _ => max_eq_left (hOne j))
  have hbound : |⟪X (σ a), X (σ b)⟫| ≤ P ^ 2 :=
    (abs_real_inner_le_norm _ _).trans (by rw [pow_two]; gcongr <;> exact hnorm _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, Finset.prod_pow]
  change |c| * |⟪X (σ a), X (σ b)⟫| + |m| ≤ (|c| + |m|) * P ^ 2
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hbound (abs_nonneg _))
    (le_mul_of_one_le_right (abs_nonneg _) (by simpa using pow_le_pow_left₀ zero_le_one hP 2))

end OverlapMoments

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

/-- A bounded multiplier times a nonnegative integrand is controlled by the iterated
second moment of the integrand under probability laws. -/
theorem abs_integral_integral_le_mul_sqrt_of_abs_le {Ω Γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Ω → Measure Γ}
    [∀ w, IsProbabilityMeasure (μ w)] {F U : Ω → Γ → ℝ}
    (hU2 : ∀ w, MemLp (U w) 2 (μ w))
    (hUm : AEStronglyMeasurable (fun w => ∫ x, U w x ∂μ w) P)
    (hUi : Integrable (fun w => ∫ x, U w x ^ 2 ∂μ w) P)
    {B A : ℝ} (hB : 0 ≤ B)
    (hUb : ∫ w, ∫ x, U w x ^ 2 ∂μ w ∂P ≤ A)
    (hF : ∀ w x, |F w x| ≤ B * U w x) :
    |∫ w, ∫ x, F w x ∂μ w ∂P| ≤ B * Real.sqrt A := by
  have hA : 0 ≤ A := (integral_nonneg fun _ => integral_nonneg fun _ =>
    sq_nonneg _).trans hUb
  have hV2 (w : Ω) : MemLp (fun _ : Γ => (1 : ℝ)) 2 (μ w) := memLp_const _
  have hVi : Integrable (fun w => ∫ _ : Γ, (1 : ℝ) ^ 2 ∂μ w) P := by
    simpa only [one_pow, integral_const, probReal_univ, one_smul] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : Ω => (1 : ℝ)) P)
  have hCS := abs_integral_integral_mul_le_of_integral_sq_le
    (U := U) (V := fun _ _ => 1) hU2 hV2 (by simpa only [mul_one] using hUm) hUi hVi
    (Real.sqrt_nonneg A) zero_le_one (by rwa [Real.sq_sqrt hA]) (by simp)
  simp only [mul_one] at hCS
  have hd : ∀ w, ‖∫ x, F w x ∂μ w‖ ≤ B * ∫ x, U w x ∂μ w := by
    intro w
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((hU2 w).integrable one_le_two |>.const_mul B)
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hF w x))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hCS.1.const_mul B) (ae_of_all _ hd)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hCS.2) hB

end ProbabilityTheory
