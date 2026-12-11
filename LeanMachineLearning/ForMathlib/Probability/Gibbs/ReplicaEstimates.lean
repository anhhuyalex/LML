/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FreshReplicas
public import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment

/-!
# Estimates for replica differences and replica pair averages

Cauchy–Schwarz bounds for `replicaDiff` and `replicaPairAverage` under a probability measure,
when the extra observable is controlled by a function with a finite fourth moment. These are
the estimates behind the `L²` control of a derivative along a Gibbs path.

The section `Bounds` adds the uniform and first-moment versions: continuity of a replica Gibbs
average in a parameter of the energy (`continuousOn_integral_pi_tilted_of_le`), and the bound of
a pair average by `2 |R|²` times the kernel bound times the first moment of the observable
(`abs_replicaPairAverage_le_integral_abs`, `abs_integral_replicaPairAverage_tilted_le`).
-/

@[expose] public section

open Function ProbabilityTheory
open scoped Topology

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

/-- Both centered overlap second moments are bounded by the quenched fourth norm moment
times the square of the overlap scale. The base measure is arbitrary, using the TauCeti
measurable-tilting argument for the disorder averages. -/
theorem integral_integral_centered_overlaps_sq_le_of_fourth_moment
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E)
    {e : Ω → E → ℝ} (hem : Measurable fun p : Ω × E => e p.1 p.2) (c : ℝ) :
    let G (d : Ω) := μ.tilted (e d)
    let R (x : E) := c * ‖x‖ ^ 2
    let T (p : E × E) := c * ⟪p.1, p.2⟫
    let ρ := ∫ d, ∫ x, R x ∂(G d) ∂P
    let q := ∫ d, ∫ p, T p ∂((G d).prod (G d)) ∂P
    (∀ d, IsProbabilityMeasure (G d)) →
    (∀ d, Integrable (fun x : E => ‖x‖ ^ 4) (G d)) →
    Integrable (fun d => ∫ x, ‖x‖ ^ 4 ∂(G d)) P →
      let A := c ^ 2 * ∫ d, ∫ x, ‖x‖ ^ 4 ∂(G d) ∂P
      (Integrable (fun d => ∫ x, (R x - ρ) ^ 2 ∂(G d)) P ∧
        ∫ d, ∫ x, (R x - ρ) ^ 2 ∂(G d) ∂P ≤ A) ∧
      (Integrable (fun d => ∫ p, (T p - q) ^ 2 ∂((G d).prod (G d))) P ∧
        ∫ d, ∫ p, (T p - q) ^ 2 ∂((G d).prod (G d)) ∂P ≤ A) := by
  intro G R T ρ q hprob h4d h4i A
  have := hprob
  have hRm : Measurable R := (measurable_norm.pow_const 2).const_mul c
  have hTm : Measurable T := by dsimp only [T]; fun_prop
  have hR2 (d : Ω) : ∫ x, R x ^ 2 ∂(G d) = c ^ 2 * ∫ x, ‖x‖ ^ 4 ∂(G d) := by
    simp only [R, mul_pow, ← pow_mul, integral_const_mul, Nat.reduceMul]
  have hR (d : Ω) : MemLp R 2 (G d) := by
    refine (memLp_two_iff_integrable_sq hRm.aestronglyMeasurable).2 ?_
    simpa only [R, mul_pow, ← pow_mul, Nat.reduceMul] using (h4d d).const_mul (c ^ 2)
  -- the pair observable is dominated by the two fourth moments
  let V (p : E × E) : ℝ := c ^ 2 * ((‖p.1‖ ^ 4 + ‖p.2‖ ^ 4) / 2)
  have hTV (p : E × E) : T p ^ 2 ≤ V p := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p.1 p.2) 2
    rw [sq_abs, mul_pow] at h
    simp only [T, V, mul_pow]
    refine mul_le_mul_of_nonneg_left (h.trans ?_) (sq_nonneg c)
    nlinarith [sq_nonneg (‖p.1‖ ^ 2 - ‖p.2‖ ^ 2)]
  have hVi (d : Ω) : Integrable V ((G d).prod (G d)) :=
    ((((h4d d).comp_fst (G d)).add ((h4d d).comp_snd (G d))).div_const 2).const_mul _
  have hV (d : Ω) : ∫ p, V p ∂((G d).prod (G d)) = c ^ 2 * ∫ x, ‖x‖ ^ 4 ∂(G d) := by
    simp only [V]
    rw [integral_const_mul, integral_div,
      integral_add ((h4d d).comp_fst (G d)) ((h4d d).comp_snd (G d)),
      integral_fun_fst (fun x : E => ‖x‖ ^ 4), integral_fun_snd (fun x : E => ‖x‖ ^ 4),
      probReal_univ, one_smul]
    ring
  have hT2i (d : Ω) : Integrable (fun p => T p ^ 2) ((G d).prod (G d)) :=
    (hVi d).mono' (hTm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p =>
      (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hTV p))
  have hT (d : Ω) : MemLp T 2 ((G d).prod (G d)) :=
    (memLp_two_iff_integrable_sq hTm.aestronglyMeasurable).2 (hT2i d)
  have hT2le (d : Ω) : ∫ p, T p ^ 2 ∂((G d).prod (G d)) ≤ c ^ 2 * ∫ x, ‖x‖ ^ 4 ∂(G d) :=
    (integral_mono (hT2i d) (hVi d) hTV).trans_eq (hV d)
  have hT2m : Measurable fun d => ∫ p, T p ^ 2 ∂((G d).prod (G d)) :=
    measurable_integral_prod_tilted_dep hem ((hTm.pow_const 2).comp measurable_snd) hT2i
  have hT2P : Integrable (fun d => ∫ p, T p ^ 2 ∂((G d).prod (G d))) P :=
    (h4i.const_mul (c ^ 2)).mono' hT2m.aestronglyMeasurable (ae_of_all _ fun d =>
      (Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)).trans_le (hT2le d))
  have hR2P : Integrable (fun d => ∫ x, R x ^ 2 ∂(G d)) P := by
    simpa only [hR2] using h4i.const_mul (c ^ 2)
  have hr := integral_integral_norm_sub_mean_sq_le (G := G) (X := fun _ => R)
    (ae_of_all P hR) (measurable_integral_tilted hem hRm).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs, sq_abs] using hR2P)
  simp only [Real.norm_eq_abs, sq_abs] at hr
  have ht := integral_integral_norm_sub_mean_sq_le (G := fun d => (G d).prod (G d))
    (X := fun _ => T) (ae_of_all P hT)
    (measurable_integral_prod_tilted_dep hem (hTm.comp measurable_snd)
      fun d => (hT d).integrable one_le_two).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs, sq_abs] using hT2P)
  simp only [Real.norm_eq_abs, sq_abs] at ht
  refine ⟨⟨hr.1, hr.2.trans_eq ?_⟩, ⟨ht.1, ht.2.trans ?_⟩⟩
  · simp only [hR2, integral_const_mul, A]
  · exact (integral_mono hT2P (h4i.const_mul (c ^ 2)) hT2le).trans_eq
      (integral_const_mul _ _)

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

section Bounds

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α} [IsFiniteMeasure μ]

/-- **Continuity of a replica Gibbs average in a parameter.** If the energies `E t` are
measurable, continuous in `t ∈ s` at every point and uniformly bounded above for `t ∈ s`, the
replica average of a bounded measurable `Y` under `μ.tilted (E t)` is continuous on `s`. No lower
bound on the energies is needed: the partition function is positive because `μ ≠ 0`. -/
theorem continuousOn_integral_pi_tilted_of_le [NeZero μ] {T : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] {s : Set T} {E : T → α → ℝ} (hEm : ∀ t ∈ s, Measurable (E t))
    (hEc : ∀ a, ContinuousOn (fun t => E t a) s) {C : ℝ} (hEb : ∀ t ∈ s, ∀ a, E t a ≤ C)
    {Y : (ι → α) → ℝ} (hY : Measurable Y) {K : ℝ} (hYb : ∀ σ, |Y σ| ≤ K) :
    ContinuousOn (fun t => ∫ σ, Y σ ∂(Measure.pi fun _ : ι => μ.tilted (E t))) s := by
  simp_rw [integral_pi_tilted_eq_div]
  have hcont (Z : (ι → α) → ℝ) (hZ : Measurable Z) (hZb : ∀ σ, |Z σ| ≤ |K| + 1) :
      ContinuousOn (fun t => ∫ σ, Z σ * Real.exp (∑ i, E t (σ i))
        ∂(Measure.pi fun _ : ι => μ)) s := by
    refine continuousOn_of_dominated (bound := fun _ => (|K| + 1) * Real.exp (Fintype.card ι * C))
      (fun t ht => ?_) (fun t ht => ae_of_all _ fun σ => ?_) (integrable_const _)
      (ae_of_all _ fun σ => ?_)
    · exact (hZ.mul (Real.measurable_exp.comp (Finset.measurable_fun_sum _ fun i _ =>
        (hEm t ht).comp (measurable_pi_apply i)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
      refine mul_le_mul (hZb σ) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      refine (Finset.sum_le_sum fun i _ => hEb t ht (σ i)).trans_eq ?_
      simp
    · exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_finsetSum _ fun i _ => hEc (σ i)))
  refine (hcont Y hY fun σ => (hYb σ).trans ((le_abs_self K).trans (le_add_of_nonneg_right
    zero_le_one))).div ((hcont (fun _ => 1) measurable_const fun _ => by
      simp only [abs_one]; linarith [abs_nonneg K]).congr fun t _ => by simp) fun t ht => ?_
  have := neZero_measure_pi (J := ι) μ
  refine (integral_exp_pos_of_ae_le (C := Fintype.card ι * C) ?_ (ae_of_all _ fun σ => ?_)).ne'
  · exact (Finset.measurable_fun_sum _ fun i _ =>
      (hEm t ht).comp (measurable_pi_apply i)).aemeasurable
  · refine (Finset.sum_le_sum fun i _ => hEb t ht (σ i)).trans_eq ?_
    simp

/-- **Continuity of a replica Gibbs average in a parameter**, for uniformly bounded energies.
See `continuousOn_integral_pi_tilted_of_le`, which only needs an upper bound. -/
theorem continuousOn_integral_pi_tilted [NeZero μ] {T : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] {s : Set T} {E : T → α → ℝ} (hEm : ∀ t ∈ s, Measurable (E t))
    (hEc : ∀ a, ContinuousOn (fun t => E t a) s) {C : ℝ} (hEb : ∀ t ∈ s, ∀ a, |E t a| ≤ C)
    {Y : (ι → α) → ℝ} (hY : Measurable Y) {K : ℝ} (hYb : ∀ σ, |Y σ| ≤ K) :
    ContinuousOn (fun t => ∫ σ, Y σ ∂(Measure.pi fun _ : ι => μ.tilted (E t))) s :=
  continuousOn_integral_pi_tilted_of_le hEm hEc (fun t ht a => le_of_abs_le (hEb t ht a)) hY hYb

/-- **First-moment bound for `replicaPairAverage`.** A kernel bounded by `c` gives a pair average
bounded by `2 |R|² c` times the first absolute moment of the observable under the replica law. -/
theorem abs_replicaPairAverage_le_integral_abs {α R : Type*} [MeasurableSpace α] [Fintype R]
    [LinearOrder R] (ν : Measure α) [IsZeroOrProbabilityMeasure ν]
    {F : (R → α) → ℝ} (hF : Integrable F (Measure.pi fun _ : R => ν)) {U : α → α → ℝ} {c : ℝ}
    (hU : ∀ a b, |U a b| ≤ c) :
    |replicaPairAverage ν F U| ≤
      2 * (Fintype.card R : ℝ) ^ 2 * c * ∫ σ, |F σ| ∂(Measure.pi fun _ : R => ν) := by
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | hν
  · have : Nonempty (Option (Option R)) := ⟨none⟩
    have hl : replicaPairAverage (0 : Measure α) F U = 0 := by
      simp [replicaPairAverage_eq, pi_const_zero_eq_zero]
    rw [hl, abs_zero]
    rcases isEmpty_or_nonempty R with hR | hR
    · simp [Fintype.card_eq_zero]
    · simp [pi_const_zero_eq_zero]
  have hinj : Function.Injective fun r : R => (some (some r) : Option (Option R)) :=
    (Option.some_injective _).comp (Option.some_injective R)
  have hFi : Integrable (fun τ : Option (Option R) → α => F (fun r => τ (some (some r))))
      (Measure.pi fun _ => ν) :=
    (measurePreserving_pi_comp_injective ν hinj).integrable_comp_of_integrable hF
  rw [replicaPairAverage_eq, ← integral_pi_comp_injective ν hinj _ hF.abs.aestronglyMeasurable,
    ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (hFi.abs.const_mul _) (ae_of_all _ fun τ => ?_))
  simp only [abs_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_replicaPairCombination_le hU τ) (abs_nonneg _)

/-- **Environment-averaged first-moment bound for `replicaPairAverage`.** For Gibbs measures
`μ.tilted (E ω)`, a kernel bounded by `K` and a bounded observable `F`,
`|∫ ⟨F pd(U ω)⟩ dP| ≤ 2 |R|² K ∫ ⟨|F|⟩ dP`. -/
theorem abs_integral_replicaPairAverage_tilted_le {α Ω R : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] [Fintype R] [LinearOrder R] {μ : Measure α} [IsFiniteMeasure μ]
    {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    {P : Measure Ω} [IsFiniteMeasure P]
    {U : Ω → α → α → ℝ} {K : ℝ} (hKb : ∀ ω a b, |U ω a b| ≤ K) {F : (R → α) → ℝ}
    (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C) :
    |∫ ω, replicaPairAverage (μ.tilted (E ω)) F (U ω) ∂P| ≤
      2 * (Fintype.card R : ℝ) ^ 2 * K *
        ∫ ω, ∫ σ, |F σ| ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P := by
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) ((integrable_integral_pi_tilted hE
      (G := fun _ σ => |F σ|) ((continuous_abs.measurable.comp hF).comp measurable_snd)
      fun _ σ => by simpa using hFb σ).const_mul _)
    (ae_of_all _ fun ω => ?_))
  exact abs_replicaPairAverage_le_integral_abs _ (integrable_of_measurable_bound hF hFb) (hKb ω)

/-- The pair combination of a jointly measurable kernel is measurable. -/
theorem measurable_replicaPairCombination {α R : Type*} [MeasurableSpace α] [Fintype R]
    [LinearOrder R] {U : α → α → ℝ} (hU : Measurable (Function.uncurry U)) :
    Measurable (replicaPairCombination (R := R) U) := by
  have hu (i j : Option (Option R)) : Measurable fun τ : Option (Option R) → α => U (τ i) (τ j) :=
    hU.comp (f := fun τ : Option (Option R) → α => (τ i, τ j))
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  change Measurable fun τ => replicaPairCombination U τ
  simp only [replicaPairCombination_eq]
  exact ((Finset.measurable_sum _ fun p _ => hu _ _).sub
    ((Finset.measurable_sum _ fun r _ => hu _ _).const_mul _)).add ((hu _ _).const_mul _)

/-- The pair average is homogeneous in the kernel. -/
theorem replicaPairAverage_const_mul {α R : Type*} [MeasurableSpace α] [Fintype R]
    [LinearOrder R] (ν : Measure α) (F : (R → α) → ℝ) (c : ℝ) (U : α → α → ℝ) :
    replicaPairAverage ν F (fun a b => c * U a b) = c * replicaPairAverage ν F U := by
  simp only [replicaPairAverage_eq, replicaPairCombination_const_mul, ← integral_const_mul]
  congr 1
  funext τ
  ring

/-- The pair average is additive over a finite family of bounded measurable kernels, for a
bounded measurable observable under a probability law. -/
theorem replicaPairAverage_finset_sum {α R ι : Type*} [MeasurableSpace α] [Fintype R]
    [LinearOrder R] (ν : Measure α) [IsZeroOrProbabilityMeasure ν] {F : (R → α) → ℝ}
    (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C) (s : Finset ι) {U : ι → α → α → ℝ}
    (hU : ∀ k ∈ s, Measurable (Function.uncurry (U k))) {K : ℝ}
    (hUb : ∀ k ∈ s, ∀ a b, |U k a b| ≤ K) :
    replicaPairAverage ν F (fun a b => ∑ k ∈ s, U k a b) =
      ∑ k ∈ s, replicaPairAverage ν F (U k) := by
  simp only [replicaPairAverage_eq, replicaPairCombination_finset_sum, Finset.mul_sum]
  refine integral_finsetSum _ fun k hk => integrable_of_measurable_bound
    ((hF.comp (measurable_pi_iff.2 fun r => measurable_pi_apply _)).mul
      (measurable_replicaPairCombination (hU k hk))) (M := C * (2 * (Fintype.card R) ^ 2 * K))
    fun τ => ?_
  rw [abs_mul]
  exact mul_le_mul (hFb _) (abs_replicaPairCombination_le (hUb k hk) τ) (abs_nonneg _)
    ((abs_nonneg _).trans (hFb fun r => τ (some (some r))))

/-- The pair average of a difference of bounded measurable kernels is the difference of the pair
averages. -/
theorem replicaPairAverage_sub {α R : Type*} [MeasurableSpace α]
    [Fintype R] [LinearOrder R] (ν : Measure α) [IsZeroOrProbabilityMeasure ν] {F : (R → α) → ℝ}
    (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C) {U₁ U₂ : α → α → ℝ}
    (hU₁ : Measurable (Function.uncurry U₁)) (hU₂ : Measurable (Function.uncurry U₂)) {K : ℝ}
    (hU₁b : ∀ a b, |U₁ a b| ≤ K) (hU₂b : ∀ a b, |U₂ a b| ≤ K) :
    replicaPairAverage ν F (fun a b => U₁ a b - U₂ a b) =
      replicaPairAverage ν F U₁ - replicaPairAverage ν F U₂ := by
  have h := replicaPairAverage_finset_sum ν hF hFb (Finset.univ : Finset (Fin 2))
    (U := ![U₁, fun a b => -U₂ a b]) (K := K)
    (fun k _ => by fin_cases k; exacts [hU₁, hU₂.neg])
    (fun k _ a b => by fin_cases k; exacts [hU₁b a b, by simpa using hU₂b a b])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hn : replicaPairAverage ν F (fun a b => -U₂ a b) = -replicaPairAverage ν F U₂ := by
    simpa using replicaPairAverage_const_mul ν F (-1) U₂
  simpa only [hn, sub_eq_add_neg] using h

end Bounds

end MeasureTheory
