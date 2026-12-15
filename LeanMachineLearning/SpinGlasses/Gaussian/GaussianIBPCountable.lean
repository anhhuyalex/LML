/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Finset.MonotoneExhaustion
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AverageLipschitz
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CauchySchwarz
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianExp
public import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProd
public import LeanMachineLearning.SpinGlasses.Gaussian.GaussianIBP

/-!
# Gaussian integration by parts for a countable configuration space

This file extends the replica covariance formula of `SpinGlasses/Gaussian/GaussianIBP.lean` to a
**countable** configuration space `α` ([Panchenko, 2013, Lemma 1.2, Eqs. (1.30)--(1.35)]).  The
reference weights `G : α → ℝ` are nonnegative and summable, `(x, y)` is a Gaussian process with
`x` centered and uniformly bounded second moments, and the Gibbs weights are
`G a exp (y a) / ∑ᵦ G b exp (y b)`.  Gibbs averages over `n` replicas are series over `R → α`.

Points of zero weight do not contribute (`tsum_replica_average_eq_tsum_subtype_pos`), so one may
assume `G > 0`.  The proof then truncates `α` to finite sets `A m` increasing to `α`, applies the
finite formula
`SpinGlasses.integral_gibbs_replica_average_gaussian_option` on the finite type `↥(A m)`
(`integral_truncated_gibbs_replica_average_gaussian`, which uses the bridge
`integral_pi_count_tilted_subtype` between replica averages on `↥A` and series on `α`), and passes
to the limit `m → ∞` by dominated convergence:

* for each fixed disorder the truncated weights are dominated by `g a / g a₁` and converge
  (`truncated_gibbs_weights`), so Tannery's theorem for series over `R → α`
  (`tendsto_tsum_prod_pi`) gives the pointwise limit;
* the disorder-dependent bound `M ∑_b (g b / g a₁) |x b|` is integrable by the Gaussian estimate
  `ProbabilityTheory.ae_summable_and_integrable_tsum_mul_exp`, which uses the exponential moments of
  the Gaussian increments `y b - y a₁` and Cauchy--Schwarz;
* `tendsto_integral_truncated_replica_average` puts the two together.

## Main declaration

* `SpinGlasses.integral_gibbs_replica_average_gaussian_countable`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Function
open scoped Matrix Topology

namespace SpinGlasses

variable {α J R : Type*}

/-- **Finite truncation of a series over replicas.**  The `J`-fold product of the Gibbs measure
of a finite `A ⊆ α` (a measure on `J → ↥A`) integrates `Ψ ∘ val` to the series
`∑' σ, (∏ j, 1_A(σ j) g(σ j) / ∑_{b ∈ A} g b) Ψ σ` over `J → α`. -/
theorem integral_pi_count_tilted_subtype [Fintype J] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Finset α) (g : α → ℝ) (f : A → ℝ)
    (hf : ∀ b : A, Real.exp (f b) = g b) (Ψ : (J → α) → ℝ) :
    ∫ σ : J → A, Ψ (fun j => (σ j).1) ∂(Measure.pi fun _ : J => Measure.count.tilted f) =
      ∑' σ : J → α, (∏ j, if σ j ∈ A then g (σ j) / ∑ b ∈ A, g b else 0) * Ψ σ := by
  classical
  rw [integral_pi_count_tilted]
  have hZ : ∑ b : A, Real.exp (f b) = ∑ b ∈ A, g b := by
    simp_rw [hf]; exact Finset.sum_coe_sort A g
  simp_rw [hZ, hf]
  rw [tsum_eq_sum (s := Fintype.piFinset fun _ : J => A)]
  · refine Finset.sum_bij (fun σ _ => fun j => (σ j).1) (fun σ _ => ?_) (fun σ _ τ _ h => ?_)
      (fun τ hτ => ?_) (fun σ _ => ?_)
    · exact Fintype.mem_piFinset.2 fun j => (σ j).2
    · exact funext fun j => Subtype.ext (congrFun h j)
    · refine ⟨fun j => ⟨τ j, Fintype.mem_piFinset.1 hτ j⟩, Finset.mem_univ _, rfl⟩
    · congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [(σ j).2]
  · intro σ hσ
    rw [Fintype.mem_piFinset] at hσ
    push Not at hσ
    obtain ⟨j, hj⟩ := hσ
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]

/-- **Truncated Gibbs weights:** for positive summable `g` and finite sets `A m` increasing to
`α` and containing `a₀`, the truncated normalized weights `g a / ∑_{b ∈ A m} g b` (on `A m`) are
dominated by `g a / g a₀` and converge to `g a / ∑ᵦ g b`. -/
theorem truncated_gibbs_weights [DecidableEq α] {g : α → ℝ} (hg : ∀ a, 0 < g a)
    (hs : Summable g) {A : ℕ → Finset α} (hA : Monotone A) (hAu : ∀ a, ∃ m, a ∈ A m) {a₀ : α}
    (h0 : ∀ m, a₀ ∈ A m) :
    (∀ m a, 0 ≤ (if a ∈ A m then g a / ∑ b ∈ A m, g b else 0) ∧
      (if a ∈ A m then g a / ∑ b ∈ A m, g b else 0) ≤ g a / g a₀) ∧
    ∀ a, Tendsto (fun m => if a ∈ A m then g a / ∑ b ∈ A m, g b else 0) atTop
      (𝓝 (g a / ∑' b, g b)) := by
  have hSpos : ∀ m, 0 < ∑ b ∈ A m, g b := fun m =>
    Finset.sum_pos (fun b _ => hg b) ⟨a₀, h0 m⟩
  refine ⟨fun m a => ?_, fun a => ?_⟩
  · split_ifs with ha
    · refine ⟨div_nonneg (hg a).le (hSpos m).le, div_le_div_of_nonneg_left (hg a).le (hg a₀) ?_⟩
      exact Finset.single_le_sum (f := g) (fun b _ => (hg b).le) (h0 m)
    · exact ⟨le_rfl, div_nonneg (hg a).le (hg a₀).le⟩
  · have hT : Tendsto (fun m => ∑ b ∈ A m, g b) atTop (𝓝 (∑' b, g b)) :=
      hs.hasSum.comp (tendsto_atTop_finset_of_monotone hA hAu)
    have hSne : ∑' b, g b ≠ 0 := (hs.tsum_pos (fun b => (hg b).le) a₀ (hg a₀)).ne'
    obtain ⟨m₀, hm₀⟩ := hAu a
    refine ((tendsto_const_nhds.div hT hSne)).congr' ?_
    filter_upwards [eventually_ge_atTop m₀] with m hm
    simp [hA hm hm₀]

/-- **Convergence of truncated replica averages.** -/
theorem tendsto_truncated_replica_average [Fintype J] [DecidableEq α] {g : α → ℝ}
    (hg : ∀ a, 0 < g a) (hs : Summable g) {A : ℕ → Finset α} (hA : Monotone A)
    (hAu : ∀ a, ∃ m, a ∈ A m) {a₀ : α} (h0 : ∀ m, a₀ ∈ A m) {Ψ : (J → α) → ℝ}
    (hΨ : Summable fun σ : J → α => (∏ j, g (σ j) / g a₀) * |Ψ σ|) :
    Tendsto (fun m => ∑' σ : J → α,
        (∏ j, if σ j ∈ A m then g (σ j) / ∑ b ∈ A m, g b else 0) * Ψ σ) atTop
      (𝓝 (∑' σ : J → α, (∏ j, g (σ j) / ∑' b, g b) * Ψ σ)) := by
  obtain ⟨hb, ht⟩ := truncated_gibbs_weights hg hs hA hAu h0
  exact tendsto_tsum_prod_pi (w := fun m a => if a ∈ A m then g a / ∑ b ∈ A m, g b else 0)
    (w₀ := fun a => g a / ∑' b, g b) (B := fun a => g a / g a₀) (Eventually.of_forall hb) ht hΨ

/-- **Domination bound for a truncated replica average.**  For `g > 0`, a finite `A ∋ a₁` and a
bounded observable `Φ`,
`|∑_σ (∏ⱼ 1_A g/∑_A g)(σ j) Φ(σ) χ(σ j₀)| ≤ M ∑_b (g b / g a₁) |χ b|`. -/
theorem abs_tsum_truncated_mul_eval_le [Fintype J] [DecidableEq α] {g : α → ℝ}
    (hg : ∀ a, 0 < g a) {A : Finset α} {a₁ : α} (ha₁ : a₁ ∈ A) (χ : α → ℝ) (j₀ : J)
    {Φ : (J → α) → ℝ} {M : ℝ} (hΦ : ∀ σ, |Φ σ| ≤ M)
    (hs : Summable fun b => g b / g a₁ * |χ b|) :
    |∑' σ : J → α, (∏ j, if σ j ∈ A then g (σ j) / ∑ b ∈ A, g b else 0) *
        (Φ σ * χ (σ j₀))| ≤ M * ∑' b, g b / g a₁ * |χ b| := by
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have : Nonempty A := ⟨⟨a₁, ha₁⟩⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΦ (fun _ => a₁))
  have hf : ∀ b : A, Real.exp (Real.log (g b.1)) = g b.1 := fun b => Real.exp_log (hg _)
  rw [← integral_pi_count_tilted_subtype A g (fun b : A => Real.log (g b.1)) hf
    (fun σ => Φ σ * χ (σ j₀))]
  refine (abs_integral_pi_count_tilted_mul_eval_le (R := J) (fun b : A => Real.log (g b.1))
    (fun b : A => χ b.1) j₀ (Φ := fun σ => Φ fun j => (σ j).1) fun σ => hΦ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hM
  rw [integral_count_tilted]
  simp_rw [hf]
  have hS : ∑ b : A, g b.1 = ∑ b ∈ A, g b := Finset.sum_coe_sort A g
  have hSge : g a₁ ≤ ∑ b ∈ A, g b :=
    Finset.single_le_sum (f := g) (fun b _ => (hg b).le) ha₁
  calc ∑ a : A, g a.1 / (∑ b : A, g b.1) * |χ a.1|
      ≤ ∑ a : A, g a.1 / g a₁ * |χ a.1| := by
        rw [hS]
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact div_le_div_of_nonneg_left (hg _).le (hg a₁) hSge
    _ = ∑ a ∈ A, g a / g a₁ * |χ a| := Finset.sum_coe_sort A fun a => g a / g a₁ * |χ a|
    _ ≤ ∑' a, g a / g a₁ * |χ a| :=
        hs.sum_le_tsum _ fun a _ => mul_nonneg (div_nonneg (hg a).le (hg a₁).le) (abs_nonneg _)

/-- **Bound for a truncated replica average of a bounded observable:** `|⟨Ψ⟩| ≤ K` if `|Ψ| ≤ K`. -/
theorem abs_tsum_truncated_le [Fintype J] [DecidableEq α] {g : α → ℝ}
    (hg : ∀ a, 0 < g a) {A : Finset α} {a₁ : α} (ha₁ : a₁ ∈ A) {Ψ : (J → α) → ℝ} {K : ℝ}
    (hΨ : ∀ σ, |Ψ σ| ≤ K) :
    |∑' σ : J → α, (∏ j, if σ j ∈ A then g (σ j) / ∑ b ∈ A, g b else 0) * Ψ σ| ≤ K := by
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have : Nonempty A := ⟨⟨a₁, ha₁⟩⟩
  have hf : ∀ b : A, Real.exp (Real.log (g b.1)) = g b.1 := fun b => Real.exp_log (hg _)
  rw [← integral_pi_count_tilted_subtype A g (fun b : A => Real.log (g b.1)) hf Ψ]
  exact abs_integral_pi_count_tilted_le (R := J) _ (Ψ := fun σ : J → A => Ψ fun j => (σ j).1)
    fun σ => hΨ _

/-- **Bound for the covariance correction of the replica formula:** if `|Φ| ≤ M` and `|C| ≤ v`,
then the integrand on the right-hand side is at most `2 n v M` in absolute value. -/
theorem abs_mul_sum_sub_card_mul_le [Fintype R] {C : α → α → ℝ} {v : ℝ}
    (hC : ∀ a b, |C a b| ≤ v) {Φ : (R → α) → ℝ} {M : ℝ} (hΦ : ∀ σ, |Φ σ| ≤ M) (r₀ : R)
    (τ : Option R → α) :
    |Φ (fun r => τ (some r)) * (∑ r, C (τ (some r₀)) (τ (some r)) -
      Fintype.card R * C (τ (some r₀)) (τ none))| ≤
      M * (Fintype.card R * v + Fintype.card R * v) := by
  rw [abs_mul]
  refine mul_le_mul (hΦ _) ((abs_sub _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
    ((abs_nonneg _).trans (hΦ fun r => τ (some r)))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ => hC _ _).trans_eq ?_)
    simp
  · rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hC _ _) (Nat.cast_nonneg _)

section Truncation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Measurability of a truncated replica average in the random weights. -/
theorem aemeasurable_tsum_prod_pi_of_forall_notMem [Fintype J] {A : Finset α} {w : Ω → α → ℝ}
    (hw : ∀ a, AEMeasurable (fun ω => w ω a) P) (hw0 : ∀ ω a, a ∉ A → w ω a = 0)
    {Ψ : Ω → (J → α) → ℝ} (hΨ : ∀ σ, AEMeasurable (fun ω => Ψ ω σ) P) :
    AEMeasurable (fun ω => ∑' σ : J → α, (∏ j, w ω (σ j)) * Ψ ω σ) P := by
  classical
  have h : ∀ ω, ∑' σ : J → α, (∏ j, w ω (σ j)) * Ψ ω σ =
      ∑ σ ∈ Fintype.piFinset fun _ : J => A, (∏ j, w ω (σ j)) * Ψ ω σ := fun ω => by
    refine tsum_eq_sum fun σ hσ => ?_
    rw [Fintype.mem_piFinset] at hσ
    push Not at hσ
    obtain ⟨j, hj⟩ := hσ
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (hw0 ω _ hj), zero_mul]
  simp_rw [h]
  exact Finset.aemeasurable_fun_sum _ fun σ _ =>
    (Finset.aemeasurable_fun_prod _ fun j _ => hw (σ j)).mul (hΨ σ)

/-- **The replica formula for a finite truncation of a countable configuration space**, written
as series over `R → α` and `Option R → α` with the truncated Gibbs weights. -/
theorem integral_truncated_gibbs_replica_average_gaussian [DecidableEq α] [Fintype R]
    (x y : α → Ω → ℝ)
    (hxy : IsGaussianProcess (Sum.elim x y) P)
    (hx : ∀ a, ∫ ω, x a ω ∂P = 0)
    (C : α → α → ℝ) (hC : ∀ a b, C a b = ∫ ω, x a ω * y b ω ∂P) (G : α → ℝ)
    (hG : ∀ a, 0 < G a) (A : Finset α) (hA : A.Nonempty) (r₀ : R) (Φ : (R → α) → ℝ) :
    ∫ ω, ∑' σ : R → α, (∏ r, if σ r ∈ A then G (σ r) * Real.exp (y (σ r) ω) /
          ∑ b ∈ A, G b * Real.exp (y b ω) else 0) * (Φ σ * x (σ r₀) ω) ∂P =
      ∫ ω, ∑' τ : Option R → α, (∏ o, if τ o ∈ A then G (τ o) * Real.exp (y (τ o) ω) /
          ∑ b ∈ A, G b * Real.exp (y b ω) else 0) *
        (Φ (fun r => τ (some r)) * (∑ r, C (τ (some r₀)) (τ (some r)) -
          Fintype.card R * C (τ (some r₀)) (τ none))) ∂P := by
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have : Nonempty A := hA.to_subtype
  have hxyA : HasGaussianLaw (fun ω (s : A ⊕ A) =>
      Sum.elim (fun b : A => x b.1) (fun b : A => y b.1) s ω) P := by
    have h := (hxy.comp_right (Sum.map (Subtype.val : A → α) (Subtype.val : A → α))
      ).hasGaussianLaw_pi
    have e : (Sum.elim x y ∘ Sum.map (Subtype.val : A → α) (Subtype.val : A → α)) =
        Sum.elim (fun b : A => x b.1) (fun b : A => y b.1) := by
      funext s; cases s <;> rfl
    rwa [e] at h
  have h := integral_gibbs_replica_average_gaussian_option (R := R) (fun (b : A) ω => x b.1 ω)
    (fun (b : A) ω => y b.1 ω) hxyA (fun b => hx b.1) (fun b b' => C b.1 b'.1)
    (fun b b' => hC _ _) (fun b => Real.log (G b.1)) r₀ (fun σ => Φ fun r => (σ r).1)
  have hf : ∀ (ω : Ω) (b : A), Real.exp (y b.1 ω + Real.log (G b.1)) = G b.1 * Real.exp (y b.1 ω) :=
    fun ω b => by rw [Real.exp_add, Real.exp_log (hG _), mul_comm]
  have e1 : ∀ ω, ∫ σ : R → A, Φ (fun r => (σ r).1) * x (σ r₀).1 ω ∂(Measure.pi fun _ : R =>
        Measure.count.tilted fun b : A => y b.1 ω + Real.log (G b.1)) =
      ∑' σ : R → α, (∏ r, if σ r ∈ A then G (σ r) * Real.exp (y (σ r) ω) /
          ∑ b ∈ A, G b * Real.exp (y b ω) else 0) * (Φ σ * x (σ r₀) ω) := fun ω =>
    integral_pi_count_tilted_subtype A (fun a => G a * Real.exp (y a ω))
      (fun b : A => y b.1 ω + Real.log (G b.1)) (hf ω) (fun σ => Φ σ * x (σ r₀) ω)
  have e2 : ∀ ω, ∫ τ : Option R → A, Φ (fun r => (τ (some r)).1) *
        (∑ r, C (τ (some r₀)).1 (τ (some r)).1 - Fintype.card R * C (τ (some r₀)).1 (τ none).1)
        ∂(Measure.pi fun _ : Option R =>
          Measure.count.tilted fun b : A => y b.1 ω + Real.log (G b.1)) =
      ∑' τ : Option R → α, (∏ o, if τ o ∈ A then G (τ o) * Real.exp (y (τ o) ω) /
          ∑ b ∈ A, G b * Real.exp (y b ω) else 0) *
        (Φ (fun r => τ (some r)) * (∑ r, C (τ (some r₀)) (τ (some r)) -
          Fintype.card R * C (τ (some r₀)) (τ none))) := fun ω =>
    integral_pi_count_tilted_subtype A (fun a => G a * Real.exp (y a ω))
      (fun b : A => y b.1 ω + Real.log (G b.1)) (hf ω) (fun τ => Φ (fun r => τ (some r)) *
        (∑ r, C (τ (some r₀)) (τ (some r)) - Fintype.card R * C (τ (some r₀)) (τ none)))
  simp_rw [← e1, ← e2]
  exact h

/-- **Convergence of the expected truncated replica averages.**  For positive random weights `w`
with an a.s. convergent sum and finite sets `A m` increasing to `α`, the expectation of the replica
average of `Ψ` for the weights restricted to `A m` converges to the expectation for all of `α`,
if the truncated averages are dominated by an integrable `B`. -/
theorem tendsto_integral_truncated_replica_average [Fintype J] [DecidableEq α] {w : α → Ω → ℝ}
    (hw0 : ∀ a ω, 0 < w a ω) (hwm : ∀ a, AEMeasurable (w a) P)
    (hws : ∀ᵐ ω ∂P, Summable fun a => w a ω) {A : ℕ → Finset α} (hA : Monotone A)
    (hAu : ∀ a, ∃ m, a ∈ A m) {a₀ : α} (h0 : ∀ m, a₀ ∈ A m) {Ψ : (J → α) → Ω → ℝ}
    (hΨm : ∀ σ, AEMeasurable (Ψ σ) P)
    (hΨ : ∀ᵐ ω ∂P, Summable fun σ : J → α => (∏ j, w (σ j) ω / w a₀ ω) * |Ψ σ ω|)
    {B : Ω → ℝ} (hB : Integrable B P)
    (hb : ∀ m, ∀ᵐ ω ∂P, |∑' σ : J → α,
      (∏ j, if σ j ∈ A m then w (σ j) ω / ∑ b ∈ A m, w b ω else 0) * Ψ σ ω| ≤ B ω) :
    Tendsto (fun m => ∫ ω, ∑' σ : J → α,
        (∏ j, if σ j ∈ A m then w (σ j) ω / ∑ b ∈ A m, w b ω else 0) * Ψ σ ω ∂P) atTop
      (𝓝 (∫ ω, ∑' σ : J → α, (∏ j, w (σ j) ω / ∑' b, w b ω) * Ψ σ ω ∂P)) := by
  refine tendsto_integral_of_dominated_convergence B (fun m => ?_) hB hb ?_
  · refine (aemeasurable_tsum_prod_pi_of_forall_notMem (A := A m)
      (w := fun ω a => if a ∈ A m then w a ω / ∑ b ∈ A m, w b ω else 0) (fun a => ?_)
      (fun ω a ha => ite_eq_right ha) (Ψ := fun ω σ => Ψ σ ω) hΨm).aestronglyMeasurable
    split_ifs
    exacts [(hwm a).div (Finset.aemeasurable_fun_sum _ fun b _ => hwm b), aemeasurable_const]
  · filter_upwards [hws, hΨ] with ω hs hΨω
    exact tendsto_truncated_replica_average (g := fun a => w a ω) (fun a => hw0 a ω) hs hA hAu h0
      hΨω

/-- `tendsto_integral_truncated_replica_average` for the observable `Φ(σ) x(σ j₀)` with `Φ`
bounded, if `∑_b (w b / w a₀) |x b|` converges a.s. and is integrable. -/
theorem tendsto_integral_truncated_replica_average_mul_eval [Fintype J] [DecidableEq α]
    {w x : α → Ω → ℝ} (hw0 : ∀ a ω, 0 < w a ω) (hwm : ∀ a, AEMeasurable (w a) P)
    (hws : ∀ᵐ ω ∂P, Summable fun a => w a ω) {A : ℕ → Finset α} (hA : Monotone A)
    (hAu : ∀ a, ∃ m, a ∈ A m) {a₀ : α} (h0 : ∀ m, a₀ ∈ A m) (hxm : ∀ a, AEMeasurable (x a) P)
    (hxs : ∀ᵐ ω ∂P, Summable fun b => w b ω / w a₀ ω * |x b ω|)
    (hxi : Integrable (fun ω => ∑' b, w b ω / w a₀ ω * |x b ω|) P) (j₀ : J)
    {Φ : (J → α) → ℝ} {M : ℝ} (hΦ : ∀ σ, |Φ σ| ≤ M) :
    Tendsto (fun m => ∫ ω, ∑' σ : J → α,
        (∏ j, if σ j ∈ A m then w (σ j) ω / ∑ b ∈ A m, w b ω else 0) * (Φ σ * x (σ j₀) ω) ∂P)
      atTop (𝓝 (∫ ω, ∑' σ : J → α, (∏ j, w (σ j) ω / ∑' b, w b ω) * (Φ σ * x (σ j₀) ω) ∂P)) := by
  refine tendsto_integral_truncated_replica_average hw0 hwm hws hA hAu h0
    (fun σ => aemeasurable_const.mul (hxm _)) ?_ (hxi.const_mul M) fun m => ?_
  · filter_upwards [hws, hxs] with ω hs hx
    exact summable_prod_pi_mul_abs_eval (fun a => div_nonneg (hw0 a ω).le (hw0 a₀ ω).le)
      (hs.div_const _) hx j₀ hΦ
  · filter_upwards [hxs] with ω hx
    exact abs_tsum_truncated_mul_eval_le (g := fun b => w b ω) (fun b => hw0 b ω) (h0 m)
      (fun b => x b ω) j₀ hΦ hx

/-- `tendsto_integral_truncated_replica_average` for a bounded deterministic observable. -/
theorem tendsto_integral_truncated_replica_average_of_abs_le [IsFiniteMeasure P] [Fintype J]
    [DecidableEq α] {w : α → Ω → ℝ} (hw0 : ∀ a ω, 0 < w a ω) (hwm : ∀ a, AEMeasurable (w a) P)
    (hws : ∀ᵐ ω ∂P, Summable fun a => w a ω) {A : ℕ → Finset α} (hA : Monotone A)
    (hAu : ∀ a, ∃ m, a ∈ A m) {a₀ : α} (h0 : ∀ m, a₀ ∈ A m) {Ψ : (J → α) → ℝ} {K : ℝ}
    (hΨ : ∀ σ, |Ψ σ| ≤ K) :
    Tendsto (fun m => ∫ ω, ∑' σ : J → α,
        (∏ j, if σ j ∈ A m then w (σ j) ω / ∑ b ∈ A m, w b ω else 0) * Ψ σ ∂P) atTop
      (𝓝 (∫ ω, ∑' σ : J → α, (∏ j, w (σ j) ω / ∑' b, w b ω) * Ψ σ ∂P)) := by
  refine tendsto_integral_truncated_replica_average hw0 hwm hws hA hAu h0
    (Ψ := fun σ _ => Ψ σ) (fun σ => aemeasurable_const) ?_ (integrable_const K)
    fun m => ae_of_all _ fun ω => abs_tsum_truncated_le (fun b => hw0 b ω) (h0 m) hΨ
  filter_upwards [hws] with ω hs
  have hp : ∀ σ : J → α, 0 ≤ ∏ j, w (σ j) ω / w a₀ ω := fun σ =>
    Finset.prod_nonneg fun j _ => div_nonneg (hw0 _ ω).le (hw0 a₀ ω).le
  exact ((summable_prod_pi (J := J) (f := fun _ a => w a ω / w a₀ ω)
    fun _ => hs.div_const _).mul_right K).of_nonneg_of_le
    (fun σ => mul_nonneg (hp σ) (abs_nonneg _)) fun σ => mul_le_mul_of_nonneg_left (hΨ σ) (hp σ)

/-- Summability of the Gibbs weights `G b exp (y b)` relative to a reference point `a₀`, times a
field `x` with bounded second moments: the series converges a.s. and is integrable. -/
theorem ae_summable_and_integrable_tsum_gibbs_ratio_mul_abs [Countable α] {x y : α → Ω → ℝ}
    (hy : IsGaussianProcess y P) {v : ℝ} (hx : ∀ a, MemLp (x a) 2 P)
    (hxv : ∀ a, ∫ ω, x a ω ^ 2 ∂P ≤ v) (hyv : ∀ a, ∫ ω, y a ω ^ 2 ∂P ≤ v) {G : α → ℝ}
    (hG : ∀ a, 0 ≤ G a) (hGs : Summable G) (a₀ : α) :
    (∀ᵐ ω ∂P, Summable fun b =>
        G b * Real.exp (y b ω) / (G a₀ * Real.exp (y a₀ ω)) * |x b ω|) ∧
      Integrable (fun ω => ∑' b,
        G b * Real.exp (y b ω) / (G a₀ * Real.exp (y a₀ ω)) * |x b ω|) P := by
  have hym : ∀ b, MemLp (y b) 2 P := fun b => (hy.hasGaussianLaw_eval b).memLp_two
  have hZv : ∀ b, ∫ ω, (y b ω - y a₀ ω) ^ 2 ∂P ≤ 2 * v + 2 * v := fun b => by
    have h := integral_sq_sub_le_two_mul_add (Y := fun _ => 0) ((hym b).sub (hym a₀)).integrable_sq
      (by simpa using (hym b).integrable_sq) (by simpa using (hym a₀).integrable_sq)
    simp only [sub_zero, zero_sub, neg_sq] at h
    linarith [hyv b, hyv a₀]
  have h := ae_summable_and_integrable_tsum_mul_exp (X := x) (Z := fun b ω => y b ω - y a₀ ω)
    hG hGs (fun b => hy.hasGaussianLaw_fun_sub) hx hxv hZv
  have e : ∀ ω b, G b * Real.exp (y b ω) / (G a₀ * Real.exp (y a₀ ω)) * |x b ω| =
      (G a₀)⁻¹ * (G b * (|x b ω| * Real.exp (y b ω - y a₀ ω))) := fun ω b => by
    rw [Real.exp_sub]
    ring
  simp_rw [e, tsum_mul_left]
  exact ⟨h.1.mono fun ω hω => hω.mul_left _, h.2.const_mul _⟩

/-- The case of strictly positive weights of
`integral_gibbs_replica_average_gaussian_countable`. -/
private theorem integral_gibbs_replica_average_gaussian_countable_of_pos [Countable α] [Nonempty α]
    [Fintype R] (x y : α → Ω → ℝ) (hxy : IsGaussianProcess (Sum.elim x y) P)
    (hx : ∀ a, ∫ ω, x a ω ∂P = 0) {v : ℝ}
    (hxv : ∀ a, ∫ ω, x a ω ^ 2 ∂P ≤ v) (hyv : ∀ a, ∫ ω, y a ω ^ 2 ∂P ≤ v)
    (C : α → α → ℝ) (hC : ∀ a b, C a b = ∫ ω, x a ω * y b ω ∂P) (G : α → ℝ)
    (hG : ∀ a, 0 < G a) (hGs : Summable G) (r₀ : R) (Φ : (R → α) → ℝ) {M : ℝ}
    (hΦ : ∀ σ, |Φ σ| ≤ M) :
    ∫ ω, ∑' σ : R → α, (∏ r, G (σ r) * Real.exp (y (σ r) ω) /
          ∑' b, G b * Real.exp (y b ω)) * (Φ σ * x (σ r₀) ω) ∂P =
      ∫ ω, ∑' τ : Option R → α, (∏ o, G (τ o) * Real.exp (y (τ o) ω) /
          ∑' b, G b * Real.exp (y b ω)) *
        (Φ (fun r => τ (some r)) * (∑ r, C (τ (some r₀)) (τ (some r)) -
          Fintype.card R * C (τ (some r₀)) (τ none))) ∂P := by
  classical
  have hP := hxy.isProbabilityMeasure
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨A, hA, hAu, hA0⟩ := Finset.exists_monotone_seq_forall_exists_mem {a₀}
  simp only [Finset.singleton_subset_iff] at hA0
  have hy : IsGaussianProcess y P := hxy.comp_right Sum.inr
  have hxm : ∀ b, MemLp (x b) 2 P := fun b =>
    (hxy.hasGaussianLaw_eval (t := Sum.inl b)).memLp_two
  have hym : ∀ b, MemLp (y b) 2 P := fun b => (hy.hasGaussianLaw_eval b).memLp_two
  have hw0 : ∀ a ω, 0 < G a * Real.exp (y a ω) := fun a ω => mul_pos (hG a) (Real.exp_pos _)
  have hwm : ∀ a, AEMeasurable (fun ω => G a * Real.exp (y a ω)) P := fun a =>
    (Real.measurable_exp.comp_aemeasurable (hy.aemeasurable a)).const_mul _
  have hws : ∀ᵐ ω ∂P, Summable fun a => G a * Real.exp (y a ω) := by
    simpa using (ae_summable_and_integrable_tsum_mul_exp (X := fun _ _ => (1 : ℝ))
      (fun a => (hG a).le) hGs hy.hasGaussianLaw_eval (fun _ => memLp_const 1) (a := 1)
      (by simp) hyv).1
  obtain ⟨hxs, hxi⟩ := ae_summable_and_integrable_tsum_gibbs_ratio_mul_abs hy hxm hxv hyv
    (fun a => (hG a).le) hGs a₀
  have hCb : ∀ a b, |C a b| ≤ v := fun a b => by
    have h := abs_integral_mul_le_weighted_add (hxm a) (hym b) one_pos
    rw [hC]
    linarith [hxv a, hyv b]
  refine tendsto_nhds_unique ((tendsto_integral_truncated_replica_average_mul_eval hw0 hwm hws hA
    hAu hA0 (fun a => (hxm a).aemeasurable) hxs hxi r₀ hΦ).congr fun m => ?_)
    (tendsto_integral_truncated_replica_average_of_abs_le (J := Option R) hw0 hwm hws hA hAu hA0
      (abs_mul_sum_sub_card_mul_le hCb hΦ r₀))
  exact integral_truncated_gibbs_replica_average_gaussian x y hxy hx C hC G hG (A m)
    ⟨a₀, hA0 m⟩ r₀ Φ

/-- Points of zero weight do not contribute to a replica average. -/
theorem tsum_replica_average_eq_tsum_subtype_pos [Fintype J] {G : α → ℝ} (hG : ∀ a, 0 ≤ G a)
    (e : α → ℝ) (Ψ : (J → α) → ℝ) :
    (∑' σ : J → α, (∏ j, G (σ j) * e (σ j) / ∑' b, G b * e b) * Ψ σ) =
      ∑' σ : J → {a // 0 < G a}, (∏ j, G (σ j) * e (σ j) /
        ∑' b : {a // 0 < G a}, G b * e b) * Ψ (fun j => σ j) := by
  have h0 : ∀ a, ¬ 0 < G a → G a = 0 := fun a ha => (hG a).antisymm' (not_lt.1 ha)
  have hZ : ∑' b : {a // 0 < G a}, G b * e b = ∑' b, G b * e b :=
    Subtype.val_injective.tsum_eq (f := fun b => G b * e b) fun b hb =>
      ⟨⟨b, not_not.1 fun h => hb (by simp [h0 b h])⟩, rfl⟩
  rw [hZ, tsum_pi_eq_tsum_pi_subtype fun σ j hj => ?_]
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0 _ hj]), zero_mul]

/-- **Gaussian integration by parts for a countable configuration space
(Panchenko Lemma 1.2, Eqs. (1.30)–(1.35)).**  Let `α` be countable, `G ≥ 0` summable (a finite
measure on `α`), and `(x, y)` a Gaussian process with `𝔼 x(a) = 0` and `𝔼 x(a)², 𝔼 y(a)² ≤ v`.
The Gibbs weights `G a exp (y a) / ∑ᵦ G b exp (y b)` are an a.s. well defined probability on `α`
when `G ≠ 0` (when `G = 0` both sides vanish), and for a bounded observable `Φ` of `n = |R|`
replicas,
`𝔼⟨Φ x(σ^{r₀})⟩ = 𝔼⟨Φ (∑ᵣ C(σ^{r₀}, σʳ) - n C(σ^{r₀}, σ^{n+1}))⟩`
(`⟨·⟩` are series over `R → α` and `Option R → α`).  The book also takes `y` centered, which the
proof does not use.  Proof: Eq. (1.29) for finite truncations
(`integral_gibbs_replica_average_gaussian_option`) and dominated convergence, on the points of
positive weight. -/
theorem integral_gibbs_replica_average_gaussian_countable [Countable α]
    [Fintype R] (x y : α → Ω → ℝ) (hxy : IsGaussianProcess (Sum.elim x y) P)
    (hx : ∀ a, ∫ ω, x a ω ∂P = 0) {v : ℝ}
    (hxv : ∀ a, ∫ ω, x a ω ^ 2 ∂P ≤ v) (hyv : ∀ a, ∫ ω, y a ω ^ 2 ∂P ≤ v)
    (C : α → α → ℝ) (hC : ∀ a b, C a b = ∫ ω, x a ω * y b ω ∂P) (G : α → ℝ)
    (hG : ∀ a, 0 ≤ G a) (hGs : Summable G) (r₀ : R) (Φ : (R → α) → ℝ) {M : ℝ}
    (hΦ : ∀ σ, |Φ σ| ≤ M) :
    ∫ ω, ∑' σ : R → α, (∏ r, G (σ r) * Real.exp (y (σ r) ω) /
          ∑' b, G b * Real.exp (y b ω)) * (Φ σ * x (σ r₀) ω) ∂P =
      ∫ ω, ∑' τ : Option R → α, (∏ o, G (τ o) * Real.exp (y (τ o) ω) /
          ∑' b, G b * Real.exp (y b ω)) *
        (Φ (fun r => τ (some r)) * (∑ r, C (τ (some r₀)) (τ (some r)) -
          Fintype.card R * C (τ (some r₀)) (τ none))) ∂P := by
  simp_rw [fun ω => tsum_replica_average_eq_tsum_subtype_pos (J := R) hG (fun a => Real.exp (y a ω))
      fun σ => Φ σ * x (σ r₀) ω,
    fun ω => tsum_replica_average_eq_tsum_subtype_pos (J := Option R) hG
      (fun a => Real.exp (y a ω)) fun τ => Φ (fun r => τ (some r)) *
        (∑ r, C (τ (some r₀)) (τ (some r)) - Fintype.card R * C (τ (some r₀)) (τ none))]
  rcases isEmpty_or_nonempty {a // 0 < G a} with hS | hS
  · have : IsEmpty (R → {a // 0 < G a}) := ⟨fun σ => hS.elim (σ r₀)⟩
    have : IsEmpty (Option R → {a // 0 < G a}) := ⟨fun σ => hS.elim (σ none)⟩
    simp only [tsum_empty]
  have hxy' := hxy.comp_right (Sum.map (Subtype.val : {a // 0 < G a} → α)
    (Subtype.val : {a // 0 < G a} → α))
  rw [Sum.elim_comp_map] at hxy'
  exact integral_gibbs_replica_average_gaussian_countable_of_pos _ _ hxy' (fun a => hx a)
    (fun a => hxv a) (fun a => hyv a) (fun a b => C a b) (fun a b => hC a b) (fun a => G a)
    (fun a => a.2) (hGs.subtype _) r₀ (fun σ => Φ fun r => σ r) fun σ => hΦ _

end Truncation

end SpinGlasses
