/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ApproxIBPTerms

/-!
# The main terms of the cavity interpolation (Talagrand, Corollary 4.6.6)

Talagrand, *Spin Glasses*, Section 4.6, Corollary 4.6.6. After approximate integration by parts,
the derivative of the cavity interpolation is a sum of main terms
(`sum_hopfieldCavityMainTerm_sub_eq`) and error terms. Every main term carries a factor `S - q₀`
(off the diagonal), `S - ρ₀` (on it) or `w - μ` (the book's term III), where
`S(x, y) = ∑_{k ∈ s} u_k(x) u_k(y)` is the cavity overlap form. This file bounds them by the
average of these deviations.

* `abs_sum_hopfieldCavityMainTerm_add_replicaDiff_sub_le`: at a fixed path measure, the main terms
  and the term III, minus the diagonal remainder `β (ρ₀ - q₀) ⟨Θ ε_j⟩`, are at most a constant
  times `⟨(1 + |G(ρ^j)|) D⟩`, where `D` is the sum of all deviations over `|R| + 2` replicas.
* `exists_abs_integral_pi_hopfieldCavityPath_sub_sub_le`: the interpolation `F(t₁) - F(t₀)` on
  any `[t₀, t₁] ⊆ [0, 1]` equals `(t₁ - t₀)` times the diagonal remainder, up to Gibbs averages of
  the deviations and of `∑_k u_k⁴`, with a constant `exp(C₀ + C₁ T)`.
* `abs_integral_pi_hopfieldCavityPath_one_sub_le`: the four replica-symmetric relations
  (4.184)–(4.187) for the Gibbs measure (the path at `t = 1`), at fixed cavity data.

## Differences with the book

* The book bounds each term separately through Lemma 4.6.5 with `f* = (|f_t| + |∂f_t|) |S - r|`.
  Here all deviations are collected in one nonnegative function `D` of `|R| + 2` replicas, so that
  Lemma 4.6.5 (`integral_integral_integral_pi_one_add_abs_mul_le_gibbs`) is applied once.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

variable {α κ : Type*} [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α]

/-- **The main terms are controlled by the overlap deviations** (Talagrand, Corollary 4.6.6, at a
fixed path measure). Let `P` be a probability on `α × ℤˣ`, `S(x, y) = ∑_{k ∈ s} u_k(x) u_k(y)` and
`D = ∑_{o, o'} |S(ρ^o, ρ^{o'}) - c_{o o'}| + ∑_o |w(ρ^o) - μ|` over `|R| + 2` replicas, with
`c_{o o} = ρ₀` and `c_{o o'} = q₀` for `o ≠ o'`. If `|Ψ| ≤ C (1 + |G(ρ^j)|)` and `|Θ| ≤ C`, the
main terms of the interpolation (`sum_hopfieldCavityMainTerm_sub_eq`) together with the term
`β D[Ψ; ε (w - μ)]` (the book's III), minus the remainder `β (ρ₀ - q₀) ⟨Θ ε_j⟩`, are at most
`4 |β| (|β| + 1) (|R| + 1)² C ⟨(1 + |G(ρ^j)|) D⟩`. -/
theorem abs_sum_hopfieldCavityMainTerm_add_replicaDiff_sub_le {R : Type*} [Fintype R]
    [LinearOrder R] (P : Measure (α × ℤˣ)) [IsProbabilityMeasure P] (β : ℝ)
    (Ψ Θ : (R → α × ℤˣ) → ℝ) (j : R) (s : Finset κ) (u : κ → α → ℝ) (w : α → ℝ)
    (q₀ ρ₀ μ : ℝ) (G : α → ℝ) {C : ℝ} (hΨ : ∀ y, |Ψ y| ≤ C * (1 + |G (y j).1|))
    (hΘ : ∀ y, |Θ y| ≤ C) :
    let S : α → α → ℝ := fun x y => ∑ k ∈ s, u k x * u k y
    let D : (Option (Option R) → α) → ℝ := fun ρ =>
      ∑ o, ∑ o', |S (ρ o) (ρ o') - if o = o' then ρ₀ else q₀| + ∑ o, |w (ρ o) - μ|
    |(∑ k ∈ s, hopfieldCavityMainTerm P β Ψ Θ j (u k) / 2 -
          q₀ / 2 * hopfieldCavityMainTerm P β Ψ Θ j (fun _ => 1)) +
        β * replicaDiff P Ψ (fun x => ((x.2 : ℤ) : ℝ) * (w x.1 - μ)) -
        β * (ρ₀ - q₀) * ∫ y, Θ y * (((y j).2 : ℤ) : ℝ) ∂(Measure.pi fun _ : R => P)| ≤
      4 * |β| * (|β| + 1) * (Fintype.card R + 1) ^ 2 * C *
        ∫ τ, (1 + |G (τ (some (some j))).1|) * D (fun o => (τ o).1)
          ∂(Measure.pi fun _ : Option (Option R) => P) := by
  intro S D
  set n : ℝ := (Fintype.card R : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set W : (Option (Option R) → α × ℤˣ) → ℝ := fun τ =>
    (1 + |G (τ (some (some j))).1|) * D (fun o => (τ o).1) with hW
  set X := ∫ τ, W τ ∂(Measure.pi fun _ : Option (Option R) => P) with hX
  -- every single deviation is at most `D`
  have hle : ∀ {O : Type _} [Fintype O] (f : O → O → ℝ) (g : O → ℝ) (o o' : O),
      |f o o'| ≤ ∑ a, ∑ b, |f a b| + ∑ a, |g a| := fun f g o o' =>
    ((Finset.single_le_sum (f := fun b => |f o b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ o')).trans (Finset.single_le_sum (f := fun a => ∑ b, |f a b|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ o))).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hoff : ∀ (ρ : Option (Option R) → α) (o o' : Option (Option R)), o ≠ o' →
      |S (ρ o) (ρ o') - q₀| ≤ D ρ := fun ρ o o' h => by
    have := hle (fun a b => S (ρ a) (ρ b) - if a = b then ρ₀ else q₀)
      (fun a => w (ρ a) - μ) o o'
    simpa only [h, ↓reduceIte] using this
  have hdiag : ∀ (ρ : Option (Option R) → α) (o : Option (Option R)),
      |S (ρ o) (ρ o) - ρ₀| ≤ D ρ := fun ρ o => by
    have := hle (fun a b => S (ρ a) (ρ b) - if a = b then ρ₀ else q₀)
      (fun a => w (ρ a) - μ) o o
    simpa only [↓reduceIte] using this
  have hw : ∀ (ρ : Option (Option R) → α) (o : Option (Option R)), |w (ρ o) - μ| ≤ D ρ :=
    fun ρ o => (Finset.single_le_sum (f := fun a => |w (ρ a) - μ|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ o)).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hD0 : ∀ ρ, 0 ≤ D ρ := fun ρ => add_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  -- lifting averages over `|R| + 1` replicas to `|R| + 2` replicas
  have lift : ∀ f : (Option R → α × ℤˣ) → ℝ, ∫ τ, f τ ∂(Measure.pi fun _ : Option R => P) =
      ∫ τ, f (fun o => τ (some o)) ∂(Measure.pi fun _ : Option (Option R) => P) := fun f =>
    (integral_pi_comp_injective P (Option.some_injective _) f
      Integrable.of_finite.aestronglyMeasurable).symm
  -- a bound `|f| ≤ c W` integrates to `|∫ f| ≤ c X`
  have hbound : ∀ (f : (Option (Option R) → α × ℤˣ) → ℝ) (c : ℝ), (∀ τ, |f τ| ≤ c * W τ) →
      |∫ τ, f τ ∂(Measure.pi fun _ : Option (Option R) => P)| ≤ c * X := fun f c hf => by
    rw [hX, ← integral_const_mul]
    exact (abs_integral_le_integral_abs).trans (integral_mono Integrable.of_finite.abs
      Integrable.of_finite hf)
  have hG1 : ∀ τ : Option (Option R) → α × ℤˣ, 1 ≤ 1 + |G (τ (some (some j))).1| := fun τ =>
    le_add_of_nonneg_right (abs_nonneg _)
  -- a replica difference `F (∑_i f_i - n f_*)` with `|F| ≤ c (1 + |G|)` and `|f| ≤ D`
  have hdiff : ∀ (F : (Option (Option R) → α × ℤˣ) → ℝ) (f : (Option (Option R) → α × ℤˣ) →
      Option R → ℝ) (c : ℝ), (∀ τ, |F τ| ≤ c * (1 + |G (τ (some (some j))).1|)) →
      (∀ τ o, |f τ o| ≤ D (fun o => (τ o).1)) →
      ∀ τ, |F τ * (∑ i, f τ (some i) - n * f τ none)| ≤ 2 * n * c * W τ := fun F f c hF hf τ => by
    have hc : 0 ≤ c * (1 + |G (τ (some (some j))).1|) := (abs_nonneg _).trans (hF τ)
    have hs : |∑ i, f τ (some i) - n * f τ none| ≤ 2 * n * D (fun o => (τ o).1) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hn0]
      have h1 : |∑ i, f τ (some i)| ≤ n * D (fun o => (τ o).1) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
          hf τ (some i)).trans ?_)
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
      nlinarith [hf τ none, hD0 (fun o => (τ o).1)]
    rw [abs_mul, hW]
    calc |F τ| * |∑ i, f τ (some i) - n * f τ none|
        ≤ c * (1 + |G (τ (some (some j))).1|) * (2 * n * D (fun o => (τ o).1)) :=
          mul_le_mul (hF τ) hs (abs_nonneg _) hc
      _ = _ := by ring
  -- the pair term
  have hPA : |replicaPairAverage P Ψ (fun x y => ((x.2 : ℤ) : ℝ) * ((y.2 : ℤ) : ℝ) *
      (S x.1 y.1 - q₀))| ≤ 3 * (n + 1) ^ 2 * C * X := by
    rw [replicaPairAverage_eq]
    refine hbound _ _ fun τ => ?_
    have hU : ∀ a b, a ≠ b → |((τ a).2 : ℤ) * (((τ b).2 : ℤ) : ℝ) * (S (τ a).1 (τ b).1 - q₀)| ≤
        D (fun o => (τ o).1) := fun a b h => by
      rw [abs_mul, abs_mul, abs_units_cast_eq_one, abs_units_cast_eq_one, one_mul, one_mul]
      exact hoff (fun o => (τ o).1) a b h
    set d := D (fun o => (τ o).1)
    have hd := hD0 (fun o => (τ o).1)
    have h1 : |∑ p : R × R with p.1 < p.2, ((τ (some (some p.1))).2 : ℤ) *
        (((τ (some (some p.2))).2 : ℤ) : ℝ) *
          (S (τ (some (some p.1))).1 (τ (some (some p.2))).1 - q₀)| ≤ n ^ 2 * d := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p hp =>
        hU _ _ ?_).trans ?_)
      · simp only [ne_eq, Option.some.injEq]
        exact (Finset.mem_filter.1 hp).2.ne
      · rw [Finset.sum_const, nsmul_eq_mul, hn]
        refine mul_le_mul_of_nonneg_right ?_ hd
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [sq])
    have h2 : |∑ r : R, ((τ (some (some r))).2 : ℤ) * (((τ (some none)).2 : ℤ) : ℝ) *
        (S (τ (some (some r))).1 (τ (some none)).1 - q₀)| ≤ n * d := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ =>
        hU _ _ (by simp)).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
    have h3 := hU (some none) none (by simp)
    have hcomb : |replicaPairCombination (fun x y : α × ℤˣ => ((x.2 : ℤ) : ℝ) *
        ((y.2 : ℤ) : ℝ) * (S x.1 y.1 - q₀)) τ| ≤ 3 * (n + 1) ^ 2 * d := by
      rw [replicaPairCombination_eq, ← hn]
      have e1 : |n * ∑ r : R, ((τ (some (some r))).2 : ℤ) * (((τ (some none)).2 : ℤ) : ℝ) *
          (S (τ (some (some r))).1 (τ (some none)).1 - q₀)| ≤ n * (n * d) := by
        rw [abs_mul, abs_of_nonneg hn0]
        exact mul_le_mul_of_nonneg_left h2 hn0
      have e2 : |n * (n + 1) / 2 * (((τ (some none)).2 : ℤ) * (((τ none).2 : ℤ) : ℝ) *
          (S (τ (some none)).1 (τ none).1 - q₀))| ≤ n * (n + 1) / 2 * d := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
      refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h1 e1))
        e2).trans ?_)
      nlinarith
    rw [abs_mul]
    refine (mul_le_mul (hΨ _) hcomb (abs_nonneg _) ((abs_nonneg _).trans (hΨ _))).trans_eq ?_
    simp only [hW, d]
    ring
  -- the diagonal term
  have hRD : |replicaDiff P Ψ (fun x : α × ℤˣ => S x.1 x.1 - ρ₀)| ≤ 2 * n * C * X := by
    rw [replicaDiff_eq_integral_of_integrable P _ _ fun _ => Integrable.of_finite, lift, ← hn]
    refine hbound _ _ fun τ => ?_
    exact hdiff (fun τ => Ψ fun r => τ (some (some r)))
      (fun τ o => S (τ (some o)).1 (τ (some o)).1 - ρ₀) C (fun τ => hΨ _)
      (fun τ o => hdiag (fun o => (τ o).1) (some o)) τ
  -- the term III
  have hRD₃ : |replicaDiff P Ψ (fun x => ((x.2 : ℤ) : ℝ) * (w x.1 - μ))| ≤ 2 * n * C * X := by
    rw [replicaDiff_eq_integral_of_integrable P _ _ fun _ => Integrable.of_finite, lift, ← hn]
    refine hbound _ _ fun τ => ?_
    refine hdiff (fun τ => Ψ fun r => τ (some (some r)))
      (fun τ o => (((τ (some o)).2 : ℤ) : ℝ) * (w (τ (some o)).1 - μ)) C (fun τ => hΨ _)
      (fun τ o => ?_) τ
    rw [abs_mul, abs_units_cast_eq_one, one_mul]
    exact hw (fun o => (τ o).1) (some o)
  -- the `Θ` term
  have hΘG : |∫ τ : Option R → α × ℤˣ, Θ (fun r => τ (some r)) *
      (∑ r, (((τ (some r)).2 : ℤ) : ℝ) *
          (S (τ (some j)).1 (τ (some r)).1 - if r = j then ρ₀ else q₀) -
        n * ((((τ none).2 : ℤ) : ℝ) * (S (τ (some j)).1 (τ none).1 - q₀)))
      ∂(Measure.pi fun _ => P)| ≤ 2 * n * C * X := by
    rw [lift]
    refine hbound _ _ fun τ => ?_
    have key := hdiff (fun τ => Θ fun r => τ (some (some r)))
      (fun τ o => (((τ (some o)).2 : ℤ) : ℝ) *
        (S (τ (some (some j))).1 (τ (some o)).1 - if o = some j then ρ₀ else q₀)) C
      (fun τ => (hΘ (fun r => τ (some (some r)))).trans (le_mul_of_one_le_right
        ((abs_nonneg _).trans (hΘ (fun r => τ (some (some r))))) (hG1 τ)))
      (fun τ o => by
        rw [abs_mul, abs_units_cast_eq_one, one_mul]
        by_cases ho : o = some j
        · subst ho; simpa only [↓reduceIte] using hdiag (fun o => (τ o).1) (some (some j))
        · simpa only [ho, ↓reduceIte] using hoff (fun o => (τ o).1) (some (some j)) (some o)
            (fun h => ho (Option.some_injective _ h).symm)) τ
    simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte] at key
    exact key
  have hsum := sum_hopfieldCavityMainTerm_sub_eq P β Ψ Θ j s u q₀ ρ₀
  dsimp only at hsum
  simp only [S, hn] at hPA hRD hΘG
  have e : ∑ k ∈ s, hopfieldCavityMainTerm P β Ψ Θ j (u k) / 2 -
      q₀ / 2 * hopfieldCavityMainTerm P β Ψ Θ j (fun _ => 1) =
      (∑ k ∈ s, hopfieldCavityMainTerm P β Ψ Θ j (u k) -
        q₀ * hopfieldCavityMainTerm P β Ψ Θ j (fun _ => 1)) / 2 := by
    rw [sub_div, Finset.sum_div]; ring
  rw [e, hsum]
  -- the remainder cancels; bound the rest
  set a := replicaPairAverage P Ψ fun x y => ((x.2 : ℤ) : ℝ) * ((y.2 : ℤ) : ℝ) *
    (∑ k ∈ s, u k x.1 * u k y.1 - q₀)
  set b := replicaDiff P Ψ fun x => ∑ k ∈ s, u k x.1 * u k x.1 - ρ₀
  set c := ∫ τ : Option R → α × ℤˣ, Θ (fun r => τ (some r)) *
    (∑ r, (((τ (some r)).2 : ℤ) : ℝ) *
        (∑ k ∈ s, u k (τ (some j)).1 * u k (τ (some r)).1 - if r = j then ρ₀ else q₀) -
      (Fintype.card R : ℝ) * ((((τ none).2 : ℤ) : ℝ) *
        (∑ k ∈ s, u k (τ (some j)).1 * u k (τ none).1 - q₀))) ∂(Measure.pi fun _ => P)
  set d := replicaDiff P Ψ fun x => ((x.2 : ℤ) : ℝ) * (w x.1 - μ)
  set r := ∫ y, Θ y * (((y j).2 : ℤ) : ℝ) ∂(Measure.pi fun _ : R => P)
  have e2 : (β * (β * (2 * a + b) + 2 * c) + 2 * β * (ρ₀ - q₀) * r) / 2 + β * d -
      β * (ρ₀ - q₀) * r = β * (β * (2 * a + b) + 2 * c) / 2 + β * d := by ring
  rw [e2]
  set Y := C * X
  have hY : 0 ≤ Y := by
    have := (abs_nonneg a).trans hPA
    have h3 : 0 < 3 * (n + 1) ^ 2 := by positivity
    nlinarith
  have hB := abs_nonneg β
  have t1 : |β * (β * (2 * a + b) + 2 * c) / 2 + β * d| ≤
      |β| * (|β| * (2 * |a| + |b|) + 2 * |c|) / 2 + |β| * |d| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_mul _ _).le)
    rw [abs_div, abs_mul, abs_two]
    gcongr
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; gcongr
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_two])
    · rw [abs_mul, abs_two]
  refine t1.trans ?_
  have hPA' : |a| ≤ 3 * (n + 1) ^ 2 * Y := by simpa only [Y, mul_assoc, hn] using hPA
  have hRD' : |b| ≤ 2 * n * Y := by simpa only [Y, mul_assoc, hn] using hRD
  have hΘG' : |c| ≤ 2 * n * Y := by simpa only [Y, mul_assoc, hn] using hΘG
  have hRD₃' : |d| ≤ 2 * n * Y := by simpa only [Y, mul_assoc, hn] using hRD₃
  calc |β| * (|β| * (2 * |a| + |b|) + 2 * |c|) / 2 + |β| * |d|
      ≤ |β| * (|β| * (2 * (3 * (n + 1) ^ 2 * Y) + 2 * n * Y) + 2 * (2 * n * Y)) / 2 +
          |β| * (2 * n * Y) := by gcongr
    _ ≤ 4 * |β| * (|β| + 1) * (n + 1) ^ 2 * Y := by
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hB hY) (by positivity : 0 ≤ |β| + 4))
        (by positivity : (0 : ℝ) ≤ n ^ 2 + n + 1)]
    _ = _ := by simp only [Y]; ring

variable [Nonempty α]

/-- **The cavity interpolation with its main and error terms bounded** (Talagrand, Section 4.6:
Lemma 4.6.4, Corollary 4.6.6 and the error estimate (4.210), at fixed cavity data). Let
`F(t) = E_{e,z} ⟨Φ + Θ ĝ_t(σ^j)⟩_t` along the cavity path, with `|Φ| ≤ C_Φ`, `|Θ| ≤ C_Θ`,
`|u_k| ≤ 1` for `k ∈ s`, `|w| ≤ C_w` and `∑_{k ∈ s} u_k² ≤ T`. For `0 ≤ t₀ < t₁ ≤ 1` there is
`t ∈ (t₀, t₁)` such that `F(t₁) - F(t₀)` differs from `(t₁ - t₀) β (ρ₀ - a²) E⟨Θ ε_j⟩_t` by at most
`(t₁ - t₀) K₀ (K_A ν(D) + K₁ / 6 ∑_{k ∈ s} ν(∑_o u_k(ρ^o)⁴))`. Here `ν` is the Gibbs average (the
path at `t = 1`, `z = 0`) over `|R| + 2` replicas, `D` collects the overlap deviations
`|S - a²|`, `|S_diag - ρ₀|` and `|w - μ|`, `K₀ = exp(C₀ + C₁ T)` comes from Lemma 4.6.5 and
`K_A, K₁` depend only on `β, |R|, C_Φ, C_Θ`. The term `β (ρ₀ - a²) ⟨Θ ε_j⟩` is the diagonal
remainder that cancels against the explicit `b² = ρ₀ - a²` terms left by integrating out `ξ`.

The proof is the mean-value form `exists_abs_integral_pi_hopfieldCavityPath_sub_le` with the
error bound `hopfieldCavitySignError_le_integral_pi_option`, then
`abs_sum_hopfieldCavityMainTerm_add_replicaDiff_sub_le` at each `(e, z)`, and Lemma 4.6.5
(`integral_integral_integral_pi_one_add_abs_mul_le_gibbs`) for the main and the error weights. -/
theorem exists_abs_integral_pi_hopfieldCavityPath_sub_sub_le [Fintype κ]
    {R : Type*} [Fintype R] [LinearOrder R] (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ)
    (s : Finset κ) (β h μ a ρ₀ : ℝ) {Φ Θ : (R → α × ℤˣ) → ℝ} {CΦ CΘ Cw T : ℝ}
    (hΦ : ∀ y, |Φ y| ≤ CΦ) (hΘ : ∀ y, |Θ y| ≤ CΘ) (j : R) (hu : ∀ k ∈ s, ∀ y, |u k y| ≤ 1)
    (hw : ∀ y, |w y| ≤ Cw) (hT : ∀ y, ∑ k ∈ s, u k y ^ 2 ≤ T) {t₀ t₁ : ℝ} (h₀ : 0 ≤ t₀)
    (h₀₁ : t₀ < t₁) (h₁ : t₁ ≤ 1) :
    let P : ℝ → (κ → ℤˣ) → ℝ → Measure (α × ℤˣ) := fun t e z =>
      hopfieldCavityPath A u w s β h μ a t (fun k => ((e k : ℤ) : ℝ)) z
    let L : Measure (κ → ℤˣ) := Measure.pi fun _ => uniformOn (Set.univ : Set ℤˣ)
    let F : ℝ → ℝ := fun t => ∫ e, ∫ z, ∫ y, Φ y + Θ y *
      (√t * ∑ k ∈ s, ((e k : ℤ) : ℝ) * u k (y j).1 + √(1 - t) * a * z)
      ∂(Measure.pi fun _ => P t e z) ∂(gaussianReal 0 1) ∂L
    let D : (Option (Option R) → α) → ℝ := fun ρ =>
      ∑ o, ∑ o', |∑ k ∈ s, u k (ρ o) * u k (ρ o') - if o = o' then ρ₀ else a ^ 2| +
        ∑ o, |w (ρ o) - μ|
    let ν : ((Option (Option R) → α) → ℝ) → ℝ := fun f =>
      ∫ e, ∫ σ, f (fun o => (σ o).1) ∂(Measure.pi fun _ => P 1 e 0) ∂L
    let n₁ : ℝ := Fintype.card (Option R)
    let n₂ : ℝ := Fintype.card (Option (Option R))
    let K₀ : ℝ := Real.exp (2 * n₂ + 1 / 2 + 2 * n₂ * (|β| * (Cw + |μ|) + |h|) +
      (3 * β ^ 2 * n₂ ^ 2 + 1) * (T + a ^ 2) / 2)
    let K₁ : ℝ := (((|β| * CΦ * n₁ + CΘ + |β| * CΘ * n₁) * |β| ^ 3 *
        (n₁ ^ 3 + 3 * n₁ ^ 2 + 8 * n₁) + 3 * |β| ^ 3 * CΘ * (n₁ ^ 3 + n₁ ^ 2)) *
      (n₁ + 1) ^ 3) * (3 * Real.exp (4 * (n₁ + 1) * |β|))
    ∃ t ∈ Set.Ioo t₀ t₁, |F t₁ - F t₀ - (t₁ - t₀) * (β * (ρ₀ - a ^ 2) *
        ∫ e, ∫ z, ∫ y, Θ y * (((y j).2 : ℤ) : ℝ) ∂(Measure.pi fun _ => P t e z)
          ∂(gaussianReal 0 1) ∂L)| ≤
      (t₁ - t₀) * K₀ * (4 * |β| * (|β| + 1) * (Fintype.card R + 1) ^ 2 * max CΦ CΘ * ν D +
        K₁ / 6 * ∑ k ∈ s, ν (fun ρ => ∑ o, u k (ρ o) ^ 4)) := by
  intro P L F D ν n₁ n₂ K₀ K₁
  classical
  have hCΦ : 0 ≤ CΦ := (abs_nonneg _).trans (hΦ (Classical.arbitrary _))
  have hCΘ : 0 ≤ CΘ := (abs_nonneg _).trans (hΘ (Classical.arbitrary _))
  have hIcc : ∀ t ∈ Set.Ioo t₀ t₁, t ∈ Set.Icc (0 : ℝ) 1 := fun t ht =>
    ⟨h₀.trans ht.1.le, ht.2.le.trans h₁⟩
  -- Gaussian integrability of the weights `(1 + |c + d z|) m`
  have hint : ∀ (t : ℝ) (e : κ → ℤˣ) (c m : (Option (Option R) → α × ℤˣ) → ℝ) (d : ℝ),
      Integrable (fun z => ∫ τ, (1 + |c τ + d * z|) * m τ
        ∂(Measure.pi fun _ : Option (Option R) => P t e z)) (gaussianReal 0 1) := by
    intro t e c m d
    obtain ⟨Bc, hBc⟩ := exists_abs_le_of_finite c
    obtain ⟨Bm, hBm⟩ := exists_abs_le_of_finite m
    have hBm0 : 0 ≤ Bm := (abs_nonneg _).trans (hBm (Classical.arbitrary _))
    have hBc0 : 0 ≤ Bc := (abs_nonneg _).trans (hBc (Classical.arbitrary _))
    refine integrable_integral_pi_hopfieldCavityPath A u w s β h μ a t _ _
      (fun τ => by fun_prop) (c₀ := (1 + Bc) * Bm) (c₁ := |d| * Bm) fun z τ => ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |c τ + d * z|)]
    calc (1 + |c τ + d * z|) * |m τ| ≤ (1 + (Bc + |d| * |z|)) * Bm := by
          refine mul_le_mul ?_ (hBm τ) (abs_nonneg _) (by positivity)
          gcongr
          exact (abs_add_le _ _).trans (add_le_add (hBc τ) (abs_mul d z).le)
      _ = (1 + Bc) * Bm + |d| * Bm * |z| := by ring
  -- the error bound of each direction
  set W : ℝ → κ → (κ → ℤˣ) → ℝ → ℝ := fun t k e z => ∫ τ,
    (1 + |√t * ∑ k' ∈ s, ((e k' : ℤ) : ℝ) * u k' (τ (some (some j))).1 + √(1 - t) * a * z|) *
      ∑ o, u k (τ o).1 ^ 4 ∂(Measure.pi fun _ : Option (Option R) => P t e z) with hW
  set C : ℝ → κ → (κ → ℤˣ) → ℝ → ℝ := fun t k e z => t * √t * K₁ * W t k e z with hC
  have hCi : ∀ t ∈ Set.Ioo t₀ t₁, ∀ k ∈ s, ∀ e, Integrable (C t k e) (gaussianReal 0 1) :=
    fun t _ k _ e => (hint t e (fun τ => √t * ∑ k' ∈ s, ((e k' : ℤ) : ℝ) *
      u k' (τ (some (some j))).1) (fun τ => ∑ o, u k (τ o).1 ^ 4) (√(1 - t) * a)).const_mul _
  have hCb : ∀ t ∈ Set.Ioo t₀ t₁, ∀ k ∈ s, ∀ e z, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      hopfieldCavitySignError A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) z Φ Θ j k x ≤
        C t k e z := fun t ht k hk e z x hx => by
    have key := hopfieldCavitySignError_le_integral_pi_option A u w s β h μ a (hIcc t ht) e z
      hΦ hΘ j k (hu k hk) hx
    dsimp only at key
    refine key.trans_eq ?_
    simp only [hC, hW, K₁, n₁, P]
    ring
  obtain ⟨t, ht, hmv⟩ := exists_abs_integral_pi_hopfieldCavityPath_sub_le A u w s β h μ a Φ Θ j
    h₀ h₀₁ h₁ C hCi hCb
  dsimp only at hmv
  refine ⟨t, ht, ?_⟩
  have ht01 := hIcc t ht
  set Ψ : (κ → ℤˣ) → ℝ → (R → α × ℤˣ) → ℝ := fun e z y => Φ y + Θ y *
    (√t * ∑ k ∈ s, ((e k : ℤ) : ℝ) * u k (y j).1 + √(1 - t) * a * z) with hΨ
  set g : (κ → ℤˣ) → ℝ → α → ℝ := fun e z y =>
    √t * ∑ k ∈ s, ((e k : ℤ) : ℝ) * u k y + √(1 - t) * a * z with hg
  set KA : ℝ := 4 * |β| * (|β| + 1) * (Fintype.card R + 1) ^ 2 * max CΦ CΘ with hKA
  -- Corollary 4.6.6 at each `(e, z)`
  have hA : ∀ e z, |(∑ k ∈ s, hopfieldCavityMainTerm (P t e z) β (Ψ e z) Θ j (u k) / 2 -
        a ^ 2 / 2 * hopfieldCavityMainTerm (P t e z) β (Ψ e z) Θ j (fun _ => 1)) +
      β * replicaDiff (P t e z) (Ψ e z) (fun x => ((x.2 : ℤ) : ℝ) * (w x.1 - μ)) -
      β * (ρ₀ - a ^ 2) * ∫ y, Θ y * (((y j).2 : ℤ) : ℝ) ∂(Measure.pi fun _ : R => P t e z)| ≤
      KA * ∫ τ, (1 + |g e z (τ (some (some j))).1|) * D (fun o => (τ o).1)
        ∂(Measure.pi fun _ : Option (Option R) => P t e z) := fun e z =>
    abs_sum_hopfieldCavityMainTerm_add_replicaDiff_sub_le (P t e z) β (Ψ e z) Θ j s u w (a ^ 2)
      ρ₀ μ (g e z) (C := max CΦ CΘ) (fun y => by
        simp only [hΨ, hg]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, mul_add, mul_one]
        exact add_le_add ((hΦ y).trans (le_max_left _ _))
          (mul_le_mul_of_nonneg_right ((hΘ y).trans (le_max_right _ _)) (abs_nonneg _)))
      fun y => (hΘ y).trans (le_max_right _ _)
  -- integrability in `z`
  have hMMi : ∀ e, Integrable (fun z =>
      ∑ k ∈ s, hopfieldCavityMainTerm (P t e z) β (Ψ e z) Θ j (u k) / 2 -
        a ^ 2 / 2 * hopfieldCavityMainTerm (P t e z) β (Ψ e z) Θ j (fun _ => 1))
      (gaussianReal 0 1) := fun e =>
    (integrable_finsetSum _ fun k _ => (integrable_hopfieldCavityMainTerm A u w s β h μ a t
      (fun k' => ((e k' : ℤ) : ℝ)) Φ Θ j (u k)).div_const 2).sub
      ((integrable_hopfieldCavityMainTerm A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) Φ Θ j
        (fun _ => 1)).const_mul _)
  have hDDi : ∀ e, Integrable (fun z =>
      β * replicaDiff (P t e z) (Ψ e z) (fun x => ((x.2 : ℤ) : ℝ) * (w x.1 - μ)))
      (gaussianReal 0 1) := fun e =>
    (integrable_replicaDiff_hopfieldCavityPath A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ))
      (Ψ e) (fun y σ => by simp only [hΨ]; ring) _).const_mul β
  have hRi : ∀ e, Integrable (fun z =>
      ∫ y, Θ y * (((y j).2 : ℤ) : ℝ) ∂(Measure.pi fun _ : R => P t e z)) (gaussianReal 0 1) :=
    fun e => integrable_integral_pi_hopfieldCavityPath A u w s β h μ a t _ _
      (fun _ => continuous_const) (c₀ := CΘ) (c₁ := 0) fun z y => by
        rw [zero_mul, add_zero, abs_mul, abs_units_cast_eq_one, mul_one]
        exact hΘ y
  have hWi : ∀ e, Integrable (fun z => ∫ τ, (1 + |g e z (τ (some (some j))).1|) *
      D (fun o => (τ o).1) ∂(Measure.pi fun _ : Option (Option R) => P t e z))
      (gaussianReal 0 1) := fun e =>
    hint t e (fun τ => √t * ∑ k ∈ s, ((e k : ℤ) : ℝ) * u k (τ (some (some j))).1)
      (fun τ => D (fun o => (τ o).1)) (√(1 - t) * a)
  -- integrate Corollary 4.6.6 over `(e, z)`
  have hz : ∀ e, |(∫ z, ∑ k ∈ s, hopfieldCavityMainTerm (P t e z) β (Ψ e z) Θ j (u k) / 2 -
        a ^ 2 / 2 * hopfieldCavityMainTerm (P t e z) β (Ψ e z) Θ j (fun _ => 1)
        ∂(gaussianReal 0 1)) +
      (∫ z, β * replicaDiff (P t e z) (Ψ e z) (fun x => ((x.2 : ℤ) : ℝ) * (w x.1 - μ))
        ∂(gaussianReal 0 1)) -
      β * (ρ₀ - a ^ 2) * ∫ z, ∫ y, Θ y * (((y j).2 : ℤ) : ℝ) ∂(Measure.pi fun _ : R => P t e z)
        ∂(gaussianReal 0 1)| ≤
      KA * ∫ z, ∫ τ, (1 + |g e z (τ (some (some j))).1|) * D (fun o => (τ o).1)
        ∂(Measure.pi fun _ : Option (Option R) => P t e z) ∂(gaussianReal 0 1) := fun e => by
    have hMD : Integrable (fun z =>
        (∑ k ∈ s, hopfieldCavityMainTerm (P t e z) β (Ψ e z) Θ j (u k) / 2 -
          a ^ 2 / 2 * hopfieldCavityMainTerm (P t e z) β (Ψ e z) Θ j (fun _ => 1)) +
        β * replicaDiff (P t e z) (Ψ e z) (fun x => ((x.2 : ℤ) : ℝ) * (w x.1 - μ)))
        (gaussianReal 0 1) := (hMMi e).add (hDDi e)
    have hR : Integrable (fun z => β * (ρ₀ - a ^ 2) *
        ∫ y, Θ y * (((y j).2 : ℤ) : ℝ) ∂(Measure.pi fun _ : R => P t e z))
        (gaussianReal 0 1) := (hRi e).const_mul _
    rw [← integral_add (hMMi e) (hDDi e), ← integral_const_mul, ← integral_sub hMD hR,
      ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ => abs_nonneg _) ((hWi e).const_mul _) (ae_of_all _ fun z => hA e z))
  have hE : |(∫ e, ∫ z, ∑ k ∈ s, hopfieldCavityMainTerm (P t e z) β (Ψ e z) Θ j (u k) / 2 -
        a ^ 2 / 2 * hopfieldCavityMainTerm (P t e z) β (Ψ e z) Θ j (fun _ => 1)
        ∂(gaussianReal 0 1) ∂L) +
      (∫ e, ∫ z, β * replicaDiff (P t e z) (Ψ e z) (fun x => ((x.2 : ℤ) : ℝ) * (w x.1 - μ))
        ∂(gaussianReal 0 1) ∂L) -
      β * (ρ₀ - a ^ 2) * ∫ e, ∫ z, ∫ y, Θ y * (((y j).2 : ℤ) : ℝ)
        ∂(Measure.pi fun _ : R => P t e z) ∂(gaussianReal 0 1) ∂L| ≤
      KA * ∫ e, ∫ z, ∫ τ, (1 + |g e z (τ (some (some j))).1|) * D (fun o => (τ o).1)
        ∂(Measure.pi fun _ : Option (Option R) => P t e z) ∂(gaussianReal 0 1) ∂L := by
    rw [← integral_add Integrable.of_finite Integrable.of_finite, ← integral_const_mul,
      ← integral_sub Integrable.of_finite Integrable.of_finite, ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans
      (integral_mono Integrable.of_finite Integrable.of_finite hz)
  -- Lemma 4.6.5 for the main terms
  have hD0 : ∀ ρ, 0 ≤ D ρ := fun ρ => by positivity
  have hE3 : ∫ e, ∫ z, ∫ τ, (1 + |g e z (τ (some (some j))).1|) * D (fun o => (τ o).1)
      ∂(Measure.pi fun _ : Option (Option R) => P t e z) ∂(gaussianReal 0 1) ∂L ≤ K₀ * ν D :=
    integral_integral_integral_pi_one_add_abs_mul_le_gibbs A u w s β h μ a ht01 hw hT
      (some (some j)) hD0
  -- the error terms, by Lemma 4.6.5
  have ht0 : 0 < √t := Real.sqrt_pos.2 (h₀.trans_lt ht.1)
  have hK₁ : 0 ≤ K₁ := by positivity
  have hErr : ∑ k ∈ s, (∫ e, ∫ z, C t k e z ∂(gaussianReal 0 1) ∂L) / (6 * √t) ≤
      K₀ * (K₁ / 6 * ∑ k ∈ s, ν (fun ρ => ∑ o, u k (ρ o) ^ 4)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hE3k : ∫ e, ∫ z, W t k e z ∂(gaussianReal 0 1) ∂L ≤
        K₀ * ν (fun ρ => ∑ o, u k (ρ o) ^ 4) :=
      integral_integral_integral_pi_one_add_abs_mul_le_gibbs A u w s β h μ a ht01 hw hT
        (some (some j)) (D := fun ρ => ∑ o, u k (ρ o) ^ 4) fun ρ => by positivity
    have hX0 : 0 ≤ ∫ e, ∫ z, W t k e z ∂(gaussianReal 0 1) ∂L :=
      integral_nonneg fun e => integral_nonneg fun z => integral_nonneg fun τ => by positivity
    have hCe : ∫ e, ∫ z, C t k e z ∂(gaussianReal 0 1) ∂L =
        t * √t * K₁ * ∫ e, ∫ z, W t k e z ∂(gaussianReal 0 1) ∂L := by
      simp only [hC, integral_const_mul]
    rw [hCe]
    calc t * √t * K₁ * (∫ e, ∫ z, W t k e z ∂(gaussianReal 0 1) ∂L) / (6 * √t)
        = t * (K₁ * ∫ e, ∫ z, W t k e z ∂(gaussianReal 0 1) ∂L) / 6 := by
          field_simp
      _ ≤ 1 * (K₁ * (K₀ * ν (fun ρ => ∑ o, u k (ρ o) ^ 4))) / 6 := by
          gcongr
          exact ht01.2
      _ = K₀ * (K₁ / 6 * ν fun ρ => ∑ o, u k (ρ o) ^ 4) := by ring
  -- combine
  have key : ∀ X M₁ M₂ Rm E₁ E₂ : ℝ, |X - (t₁ - t₀) * (M₁ + M₂)| ≤ (t₁ - t₀) * E₁ →
      |M₁ + M₂ - Rm| ≤ E₂ → |X - (t₁ - t₀) * Rm| ≤ (t₁ - t₀) * (E₁ + E₂) := by
    intro X M₁ M₂ Rm E₁ E₂ h1 h2
    have hd : 0 < t₁ - t₀ := sub_pos.2 h₀₁
    calc |X - (t₁ - t₀) * Rm| = |(X - (t₁ - t₀) * (M₁ + M₂)) + (t₁ - t₀) * (M₁ + M₂ - Rm)| := by
          ring_nf
      _ ≤ |X - (t₁ - t₀) * (M₁ + M₂)| + (t₁ - t₀) * |M₁ + M₂ - Rm| := by
          exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hd])
      _ ≤ (t₁ - t₀) * E₁ + (t₁ - t₀) * E₂ := by gcongr
      _ = _ := by ring
  have hKA : 0 ≤ KA := by positivity
  refine (key _ _ _ _ _ _ hmv hE).trans ?_
  have hd : 0 ≤ t₁ - t₀ := (sub_pos.2 h₀₁).le
  calc (t₁ - t₀) * (∑ k ∈ s, (∫ e, ∫ z, C t k e z ∂(gaussianReal 0 1) ∂L) / (6 * √t) +
        KA * ∫ e, ∫ z, ∫ τ, (1 + |g e z (τ (some (some j))).1|) * D (fun o => (τ o).1)
          ∂(Measure.pi fun _ : Option (Option R) => P t e z) ∂(gaussianReal 0 1) ∂L)
      ≤ (t₁ - t₀) * (K₀ * (K₁ / 6 * ∑ k ∈ s, ν (fun ρ => ∑ o, u k (ρ o) ^ 4)) +
          KA * (K₀ * ν D)) := by gcongr
    _ = _ := by ring

/-- **The replica-symmetric relations at fixed cavity data** (Talagrand, Section 4.6: Lemma 4.6.3
compared with `ν₁(f₁)`, before averaging over the cavity disorder). Let `P_e` be the cavity path at
`t = 1` (the Gibbs measure of the full system) with last pattern row `e`, `x_e = ∑_{k ∈ s} e_k u_k`
and `Y = β a z + β μ + h`. Under the hypotheses of
`exists_abs_integral_pi_hopfieldCavityPath_sub_sub_le` on `u, w`, the four observables of
Lemma 4.6.3 satisfy, up to the error `B` of that lemma (with `C_Φ = C_Θ = 1` and two replicas):
(a) `E⟨ε¹⟩ ≃ E tanh Y`; (b) `E⟨ε¹ε²⟩ ≃ E tanh² Y`;
(c) `E⟨ε¹ x(ρ¹)⟩ ≃ β a² (1 - E tanh² Y) + β (ρ₀ - a²)`;
(d) `E⟨ε¹ x(ρ²)⟩ ≃ β a² (1 - E tanh² Y) + β (ρ₀ - a²) E tanh² Y`, with error
`(1 + |β (ρ₀ - a²)|) B`.
These are (4.184)–(4.187) with `a² = r` and `ρ₀ = ρ`. In (c) the diagonal remainder is
`β (ρ₀ - a²) ⟨ε¹ε¹⟩ = β (ρ₀ - a²)`. In (d) it is `β (ρ₀ - a²) ⟨ε¹ε²⟩_t` at the intermediate time
`t`, which is compared with its value `E tanh² Y` at `t = 0` by the same lemma on `[0, t]`. -/
theorem abs_integral_pi_hopfieldCavityPath_one_sub_le [Fintype κ] (A : α → ℝ) (u : κ → α → ℝ)
    (w : α → ℝ) (s : Finset κ) (β h μ a ρ₀ : ℝ) {Cw T : ℝ} (hu : ∀ k ∈ s, ∀ y, |u k y| ≤ 1)
    (hw : ∀ y, |w y| ≤ Cw) (hT : ∀ y, ∑ k ∈ s, u k y ^ 2 ≤ T) :
    let L : Measure (κ → ℤˣ) := Measure.pi fun _ => uniformOn (Set.univ : Set ℤˣ)
    let P : (κ → ℤˣ) → Measure (α × ℤˣ) := fun e =>
      hopfieldCavityPath A u w s β h μ a 1 (fun k => ((e k : ℤ) : ℝ)) 0
    let x : (κ → ℤˣ) → α → ℝ := fun e y => ∑ k ∈ s, ((e k : ℤ) : ℝ) * u k y
    let Y : ℝ → ℝ := fun z => β * a * z + (β * μ + h)
    let D : (Option (Option (Fin 2)) → α) → ℝ := fun ρ =>
      ∑ o, ∑ o', |∑ k ∈ s, u k (ρ o) * u k (ρ o') - if o = o' then ρ₀ else a ^ 2| +
        ∑ o, |w (ρ o) - μ|
    let ν : ((Option (Option (Fin 2)) → α) → ℝ) → ℝ := fun f =>
      ∫ e, ∫ σ, f (fun o => (σ o).1) ∂(Measure.pi fun _ => P e) ∂L
    let n₁ : ℝ := Fintype.card (Option (Fin 2))
    let n₂ : ℝ := Fintype.card (Option (Option (Fin 2)))
    let K₀ : ℝ := Real.exp (2 * n₂ + 1 / 2 + 2 * n₂ * (|β| * (Cw + |μ|) + |h|) +
      (3 * β ^ 2 * n₂ ^ 2 + 1) * (T + a ^ 2) / 2)
    let K₁ : ℝ := (((|β| * 1 * n₁ + 1 + |β| * 1 * n₁) * |β| ^ 3 *
        (n₁ ^ 3 + 3 * n₁ ^ 2 + 8 * n₁) + 3 * |β| ^ 3 * 1 * (n₁ ^ 3 + n₁ ^ 2)) *
      (n₁ + 1) ^ 3) * (3 * Real.exp (4 * (n₁ + 1) * |β|))
    let B : ℝ := K₀ * (4 * |β| * (|β| + 1) * (Fintype.card (Fin 2) + 1) ^ 2 * ν D +
      K₁ / 6 * ∑ k ∈ s, ν (fun ρ => ∑ o, u k (ρ o) ^ 4))
    let I₂ : ℝ := ∫ z, Real.tanh (Y z) ^ 2 ∂(gaussianReal 0 1)
    |(∫ e, ∫ y, (((y 0).2 : ℤ) : ℝ) ∂(Measure.pi fun _ : Fin 2 => P e) ∂L) -
        ∫ z, Real.tanh (Y z) ∂(gaussianReal 0 1)| ≤ B ∧
      |(∫ e, ∫ y, (((y 0).2 : ℤ) : ℝ) * (((y 1).2 : ℤ) : ℝ) ∂(Measure.pi fun _ : Fin 2 => P e)
        ∂L) - I₂| ≤ B ∧
      |(∫ e, ∫ y, (((y 0).2 : ℤ) : ℝ) * x e (y 0).1 ∂(Measure.pi fun _ : Fin 2 => P e) ∂L) -
        β * a ^ 2 * (1 - I₂) - β * (ρ₀ - a ^ 2)| ≤ B ∧
      |(∫ e, ∫ y, (((y 0).2 : ℤ) : ℝ) * x e (y 1).1 ∂(Measure.pi fun _ : Fin 2 => P e) ∂L) -
        β * a ^ 2 * (1 - I₂) - β * (ρ₀ - a ^ 2) * I₂| ≤ (1 + |β * (ρ₀ - a ^ 2)|) * B := by
  have h0 := fun η => integral_hopfieldCavityPath_zero A u w s β h μ a 0 η
  dsimp only at h0 ⊢
  have h0c : ∀ η : κ → ℝ, ∫ z, ∫ y, (((y 0).2 : ℤ) : ℝ) * (a * z)
      ∂(Measure.pi fun _ : Fin 2 => hopfieldCavityPath A u w s β h μ a 0 η z)
      ∂(gaussianReal 0 1) = β * a ^ 2 * (1 - ∫ z, Real.tanh (β * a * z + (β * μ + h)) ^ 2
        ∂(gaussianReal 0 1)) := fun η => by
    linarith [(h0 η).2.2.1]
  have hsq : ∀ e : ℤˣ, ((e : ℤ) : ℝ) * ((e : ℤ) : ℝ) = 1 := fun e => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have h1 : ∀ y : Fin 2 → α × ℤˣ, ∀ r, |(((y r).2 : ℤ) : ℝ)| ≤ 1 := fun y r =>
    (abs_units_cast_eq_one _).le
  have h11 : ∀ y : Fin 2 → α × ℤˣ, |(((y 0).2 : ℤ) : ℝ) * (((y 1).2 : ℤ) : ℝ)| ≤ 1 := fun y => by
    rw [abs_mul, abs_units_cast_eq_one, abs_units_cast_eq_one, one_mul]
  have h00 : ∀ y : Fin 2 → α × ℤˣ, |(0 : ℝ)| ≤ 1 := fun y => by simp
  obtain ⟨_, _, ha⟩ := exists_abs_integral_pi_hopfieldCavityPath_sub_sub_le A u w s β h μ a ρ₀
    (Φ := fun y : Fin 2 → α × ℤˣ => (((y 0).2 : ℤ) : ℝ)) (Θ := fun _ => 0) (CΦ := 1) (CΘ := 1)
    (fun y => h1 y 0) h00 0 hu hw hT le_rfl zero_lt_one le_rfl
  obtain ⟨_, _, hb⟩ := exists_abs_integral_pi_hopfieldCavityPath_sub_sub_le A u w s β h μ a ρ₀
    (Φ := fun y : Fin 2 → α × ℤˣ => (((y 0).2 : ℤ) : ℝ) * (((y 1).2 : ℤ) : ℝ))
    (Θ := fun _ => 0) (CΦ := 1) (CΘ := 1) h11 h00 0 hu hw hT le_rfl zero_lt_one le_rfl
  obtain ⟨_, _, hc⟩ := exists_abs_integral_pi_hopfieldCavityPath_sub_sub_le A u w s β h μ a ρ₀
    (Φ := fun _ => 0) (Θ := fun y : Fin 2 → α × ℤˣ => (((y 0).2 : ℤ) : ℝ)) (CΦ := 1) (CΘ := 1)
    h00 (fun y => h1 y 0) 0 hu hw hT le_rfl zero_lt_one le_rfl
  obtain ⟨t, ht, hd⟩ := exists_abs_integral_pi_hopfieldCavityPath_sub_sub_le A u w s β h μ a ρ₀
    (Φ := fun _ => 0) (Θ := fun y : Fin 2 → α × ℤˣ => (((y 0).2 : ℤ) : ℝ)) (CΦ := 1) (CΘ := 1)
    h00 (fun y => h1 y 0) 1 hu hw hT le_rfl zero_lt_one le_rfl
  obtain ⟨_, _, hb'⟩ := exists_abs_integral_pi_hopfieldCavityPath_sub_sub_le A u w s β h μ a ρ₀
    (Φ := fun y : Fin 2 → α × ℤˣ => (((y 0).2 : ℤ) : ℝ) * (((y 1).2 : ℤ) : ℝ))
    (Θ := fun _ => 0) (CΦ := 1) (CΘ := 1) h11 h00 0 hu hw hT le_rfl ht.1 ht.2.le
  dsimp only at ha hb hc hd hb'
  simp only [zero_mul, add_zero, zero_add, Real.sqrt_zero, sub_zero, Real.sqrt_one, one_mul,
    sub_self, mul_zero, integral_zero, max_self, mul_one, fun η => (h0 η).1, fun η => (h0 η).2.1,
    h0c, hsq, hopfieldCavityPath_one, integral_const, probReal_univ,
    smul_eq_mul] at ha hb hc hd hb' ⊢
  refine ⟨ha, hb, hc, ?_⟩
  have key : ∀ X H I c B t : ℝ, |X - c * H| ≤ B → |H - I| ≤ t * B → t ≤ 1 →
      |X - c * I| ≤ (1 + |c|) * B := by
    intro X H I c B t h1 h2 ht
    have hB : 0 ≤ B := (abs_nonneg _).trans h1
    calc |X - c * I| = |(X - c * H) + c * (H - I)| := by ring_nf
      _ ≤ |X - c * H| + |c| * |H - I| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ B + |c| * (t * B) := by gcongr
      _ ≤ B + |c| * (1 * B) := by gcongr
      _ = _ := by ring
  rw [mul_assoc t] at hb'
  exact key _ _ _ _ _ _ hd hb' ht.2.le

end SpinGlasses
