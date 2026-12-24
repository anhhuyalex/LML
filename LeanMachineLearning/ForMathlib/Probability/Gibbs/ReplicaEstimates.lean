/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
public import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment

/-!
# Estimates for replica differences and replica pair averages

Cauchy–Schwarz bounds for `replicaDiff` and `replicaPairAverage` under a probability measure,
when the extra observable is controlled by a function with a finite fourth moment. These are
the estimates behind the `L²` control of a derivative along a Gibbs path. Both follow from
`integrable_and_abs_integral_pi_comp_injective_mul_le`, the Cauchy–Schwarz inequality for an
observable of some of the replicas times one of all of them.

The section `Bounds` adds the first-moment version: the bound of a pair average by `2 |R|²` times
the kernel bound times the first moment of the observable
(`abs_replicaPairAverage_le_integral_abs`, `abs_integral_replicaPairAverage_tilted_le`).

`memLp_two_and_integral_pi_abs_comp_injective` compares the first two absolute moments of an
observable of polynomial growth when it is read on some of the replicas of a larger system.
-/

@[expose] public section

open Function ProbabilityTheory
open scoped Topology

namespace MeasureTheory

/-- **Cauchy–Schwarz with spectator replicas.** If `f` is square integrable over the replicas `R`,
read on the replicas `e (R)` of a larger system `S`, and `h² ≤ d` for an observable `h` of all the
replicas and an integrable `d`, then `f h` is integrable and `|⟨f h⟩| ≤ √⟨f²⟩ √⟨d⟩`. -/
theorem integrable_and_abs_integral_pi_comp_injective_mul_le {α R S : Type*} [MeasurableSpace α]
    [Fintype R] [Fintype S] (G : Measure α) [IsProbabilityMeasure G] {e : R → S}
    (he : Injective e) {f : (R → α) → ℝ} (hf : MemLp f 2 (Measure.pi fun _ : R => G))
    {h d : (S → α) → ℝ} (hh : AEStronglyMeasurable h (Measure.pi fun _ : S => G))
    (hd : Integrable d (Measure.pi fun _ : S => G)) (hhd : ∀ σ, h σ ^ 2 ≤ d σ) :
    Integrable (fun σ : S → α => f (fun r => σ (e r)) * h σ) (Measure.pi fun _ : S => G) ∧
      |∫ σ : S → α, f (fun r => σ (e r)) * h σ ∂(Measure.pi fun _ : S => G)| ≤
        √(∫ σ, f σ ^ 2 ∂(Measure.pi fun _ : R => G)) *
          √(∫ σ, d σ ∂(Measure.pi fun _ : S => G)) := by
  have hf' : MemLp (fun σ : S → α => f fun r => σ (e r)) 2 (Measure.pi fun _ : S => G) :=
    hf.comp_measurePreserving (measurePreserving_pi_comp_injective G he)
  have hh2 : Integrable (fun σ => h σ ^ 2) (Measure.pi fun _ : S => G) :=
    hd.mono' (hh.pow 2) (ae_of_all _ fun σ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hhd σ)
  have hh' : MemLp h 2 (Measure.pi fun _ : S => G) := (memLp_two_iff_integrable_sq hh).2 hh2
  refine ⟨hf'.integrable_mul hh', abs_integral_mul_le_of_integral_sq_le hf' hh'
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_ ?_⟩
  · rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    exact (integral_pi_comp_injective G he (fun σ => f σ ^ 2)
      hf.integrable_sq.aestronglyMeasurable).le
  · rw [Real.sq_sqrt (integral_nonneg fun σ => (sq_nonneg _).trans (hhd σ))]
    exact integral_mono hh2 hd hhd

/-- **Two replicas.** The average of a function of the replicas `a` and `b` is an average over one
replica if `a = b`, and over two independent replicas otherwise. -/
theorem integral_pi_comp_eval_pair_eq_ite {α J V : Type*} [MeasurableSpace α] [Fintype J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (ν : Measure α) [IsProbabilityMeasure ν] (a b : J)
    [Decidable (a = b)] (φ : α → α → V)
    (hφ : AEStronglyMeasurable (fun p : α × α => φ p.1 p.2) (ν.prod ν))
    (hφ' : AEStronglyMeasurable (fun x => φ x x) ν) :
    ∫ σ : J → α, φ (σ a) (σ b) ∂(Measure.pi fun _ : J => ν) =
      if a = b then ∫ x, φ x x ∂ν
      else ∫ p : Fin 2 → α, φ (p 0) (p 1) ∂(Measure.pi fun _ : Fin 2 => ν) := by
  split_ifs with h
  · subst h
    exact integral_pi_eval ν a (fun x => φ x x) hφ'
  · exact (integral_pi_pair_eq_prod_of_aestronglyMeasurable ν h φ hφ).trans
      (integral_pi_pair_eq_prod_of_aestronglyMeasurable ν
        (show (0 : Fin 2) ≠ 1 by decide) φ hφ).symm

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
  obtain ⟨M, hM⟩ : ∃ M, M = √(∫ σ : R → α, f σ ^ 2 ∂(Measure.pi fun _ : R => G)) *
      (B * √(∫ x : α, ε x ^ 4 ∂G)) := ⟨_, rfl⟩
  have hterm (o : Option R) : |∫ σ : Option R → α, f (fun r => σ (some r)) * g (σ o)
      ∂(Measure.pi fun _ : Option R => G)| ≤ M := by
    have h := (integrable_and_abs_integral_pi_comp_injective_mul_le G (Option.some_injective R)
      ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hf2)
      (h := fun σ => g (σ o)) (d := fun σ => B ^ 2 * ε (σ o) ^ 4)
      (hg.comp (measurable_pi_apply o)).aestronglyMeasurable
      (((measurePreserving_eval (fun _ => G) o).integrable_comp_of_integrable hε4).const_mul _)
      fun σ => by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hgb (σ o)) 2).trans_eq (by ring)).2
    rwa [integral_const_mul, integral_pi_eval G o (fun x => ε x ^ 4) hε4.aestronglyMeasurable,
      Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB, ← hM] at h
  rw [replicaDiff_eq]
  refine ((abs_sub _ _).trans (add_le_add (b := (Fintype.card R : ℝ) * M)
    (d := (Fintype.card R : ℝ) * M) (Finset.abs_sum_le_card_mul_of_abs_le _ fun r =>
      hterm (some r)) ?_)).trans_eq (by rw [hM]; ring)
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (hterm none) (Nat.cast_nonneg _)

/-- **A pair average is bounded by its pair terms**: if `|⟨f U(τ i, τ j)⟩| ≤ b` for all pairs of
distinct replicas, the observable `f` being read on the first `|R|` ones, then
`|replicaPairAverage G f U| ≤ 2 |R|² b`. -/
theorem abs_replicaPairAverage_le_of_forall_ne {α R : Type*} [MeasurableSpace α] [Fintype R]
    [LinearOrder R] (G : Measure α) {f : (R → α) → ℝ} {U : α → α → ℝ}
    (hi : ∀ i j, i ≠ j → Integrable (fun τ : Option (Option R) → α =>
      f (fun r => τ (some (some r))) * U (τ i) (τ j)) (Measure.pi fun _ => G)) {b : ℝ}
    (hb : ∀ i j, i ≠ j → |∫ τ : Option (Option R) → α, f (fun r => τ (some (some r))) *
      U (τ i) (τ j) ∂(Measure.pi fun _ => G)| ≤ b) :
    |replicaPairAverage G f U| ≤ 2 * (Fintype.card R : ℝ) ^ 2 * b := by
  rw [replicaPairAverage_eq_combination G f U hi]
  exact abs_replicaPairCombination_scalar_le _ hb

/-- Pointwise bound on `|replicaPairAverage G f (fun a b => u a * u b)|` when `|u(x)| ≤ B * |ε(x)|`
under a probability measure `G`:
`|replicaPairAverage G f (u ⊗ u)| ≤ 3 * (|R| + 1)² * B² * √(⟨f²⟩) * √(⟨ε⁴⟩)`. -/
theorem abs_replicaPairAverage_le_of_le_mul_abs {α R : Type*} [MeasurableSpace α]
    [Fintype R] [LinearOrder R] {G : Measure α} [IsProbabilityMeasure G]
    {f : (R → α) → ℝ} {u ε : α → ℝ} {B : ℝ} (hf : Measurable f) (hu : Measurable u)
    (hub : ∀ x, |u x| ≤ B * |ε x|)
    (hf2 : Integrable (fun σ : R → α => f σ ^ 2) (Measure.pi fun _ : R => G))
    (hε4 : Integrable (fun x : α => ε x ^ 4) G) :
    |replicaPairAverage G f (fun a b => u a * u b)| ≤
      3 * ((Fintype.card R : ℝ) + 1) ^ 2 * B ^ 2 *
        Real.sqrt (∫ σ : R → α, f σ ^ 2 ∂(Measure.pi fun _ : R => G)) *
        Real.sqrt (∫ x : α, ε x ^ 4 ∂G) := by
  have hE4 (o : Option (Option R)) : Integrable (fun τ : Option (Option R) → α => ε (τ o) ^ 4)
      (Measure.pi fun _ => G) :=
    (measurePreserving_eval (fun _ => G) o).integrable_comp_of_integrable hε4
  have hE (i j : Option (Option R)) : ∫ τ : Option (Option R) → α,
      B ^ 4 * ((ε (τ i) ^ 4 + ε (τ j) ^ 4) / 2) ∂(Measure.pi fun _ => G) =
        (B ^ 2) ^ 2 * ∫ x : α, ε x ^ 4 ∂G := by
    have hev (o : Option (Option R)) :=
      integral_pi_eval G o (fun x => ε x ^ 4) hε4.aestronglyMeasurable
    have hadd := integral_add (hE4 i) (hE4 j)
    rw [hev i, hev j] at hadd
    rw [integral_const_mul, integral_div, hadd]
    ring
  have hpt (x y : α) : (u x * u y) ^ 2 ≤ B ^ 4 * ((ε x ^ 4 + ε y ^ 4) / 2) := by
    have h2 : (u x * u y) ^ 2 ≤ B ^ 4 * (ε x ^ 2 * ε y ^ 2) := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (abs_mul_le_mul_of_abs_le (hub x) (hub y))
        2).trans_eq ?_
      rw [← sq_abs (ε x), ← sq_abs (ε y)]
      ring
    exact h2.trans (mul_le_mul_of_nonneg_left
      (by linarith only [two_mul_le_add_sq (ε x ^ 2) (ε y ^ 2)]) (by positivity))
  have hterm (a b : Option (Option R)) := integrable_and_abs_integral_pi_comp_injective_mul_le G
    ((Option.some_injective (Option R)).comp (Option.some_injective R))
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hf2)
    (h := fun τ => u (τ a) * u (τ b)) (d := fun τ => B ^ 4 * ((ε (τ a) ^ 4 + ε (τ b) ^ 4) / 2))
    ((hu.comp (measurable_pi_apply a)).mul (hu.comp (measurable_pi_apply b))).aestronglyMeasurable
    ((((hE4 a).add (hE4 b)).div_const 2).const_mul _) fun τ => hpt (τ a) (τ b)
  have h := abs_replicaPairAverage_le_of_forall_ne G (U := fun a b => u a * u b)
    (fun i j _ => (hterm i j).1) (b := √(∫ σ : R → α, f σ ^ 2 ∂(Measure.pi fun _ : R => G)) *
      (B ^ 2 * √(∫ x : α, ε x ^ 4 ∂G))) fun i j _ => (hterm i j).2.trans_eq (by
        rw [hE i j, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg B)])
  refine h.trans ?_
  rw [mul_assoc (_ * B ^ 2), mul_assoc (3 * _), mul_left_comm (√_) (B ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  nlinarith [(Nat.cast_nonneg (Fintype.card R) : (0 : ℝ) ≤ Fintype.card R)]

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

/-- Powers of a centered, scaled inner product of any two coordinates are polynomially bounded. -/
theorem abs_scaled_inner_sub_pow_le_prod_one_add_norm {Γ E R : Type*}
    [SeminormedAddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype R] {X : Γ → E} (hX : ∀ x, ‖X x‖ ≤ ‖x‖) (c m : ℝ)
    (a b : R) (n : ℕ) (σ : R → Γ) :
    |(c * ⟪X (σ a), X (σ b)⟫ - m) ^ n| ≤ (|c| + |m|) ^ n * ∏ i, (1 + ‖σ i‖) ^ (2 * n) := by
  rw [abs_pow]
  refine (pow_le_pow_left₀ (abs_nonneg _)
    (abs_scaled_inner_sub_le_prod_one_add_norm hX c m a b σ) n).trans_eq ?_
  simp only [mul_pow, ← Finset.prod_pow, ← pow_mul]

/-- Extra replicas do not change the average of `|g|` or of `g²`, where `g` is a function of
polynomial growth of an observable `X` with a quadratic exponential moment, and `|g|` is square
integrable. -/
theorem memLp_two_and_integral_pi_abs_comp_injective {α E R S : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [Fintype R] [Fintype S]
    (μ : Measure α) [IsProbabilityMeasure μ] {e : R → S} (he : Injective e) {X : α → E}
    (hX : Measurable X) {K : ℝ} (hK : 0 < K)
    (hexp : Integrable (fun x => Real.exp (‖X x‖ ^ 2 / K)) μ)
    {g : (R → E) → ℝ} (hg : Measurable g) {C : ℝ} {m : ℕ}
    (hgb : ∀ x, |g x| ≤ C * ∏ l, (1 + ‖x l‖) ^ m) :
    MemLp (fun σ : S → α => |g fun l => X (σ (e l))|) 2 (Measure.pi fun _ : S => μ) ∧
      (∫ σ : S → α, |g fun l => X (σ (e l))| ∂(Measure.pi fun _ : S => μ)) =
        ∫ σ : R → α, |g fun l => X (σ l)| ∂(Measure.pi fun _ : R => μ) ∧
      (∫ σ : S → α, |g fun l => X (σ (e l))| ^ 2 ∂(Measure.pi fun _ : S => μ)) =
        ∫ σ : R → α, g (fun l => X (σ l)) ^ 2 ∂(Measure.pi fun _ : R => μ) := by
  have hgm : Measurable fun σ : R → α => g fun l => X (σ l) :=
    hg.comp (Measurable.of_eval fun l => hX.comp (measurable_pi_apply l))
  refine ⟨memLp_two_pi_comp_injective_of_poly_bound μ he hX hg hgb ?_,
    integral_pi_comp_injective μ he _
      (continuous_abs.measurable.comp hgm).aestronglyMeasurable, ?_⟩
  · simpa only [abs_norm] using
      integrable_one_add_abs_pow_of_integrable_exp_sq hX.norm.aestronglyMeasurable hK hexp m
  · simp only [sq_abs]
    exact integral_pi_comp_injective μ he _ (hgm.pow_const 2).aestronglyMeasurable

end OverlapMoments

section Bounds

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
  exact abs_mul_le_mul_of_abs_le (hFb _) (abs_replicaPairCombination_le (hUb k hk) τ)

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
